import Mochi.Foot.After
import Mochi.Foot.Build
import Mochi.Foot.DerivedRead
import Mochi.Disk.HeadAt
import Mochi.Disk.HeadTab
/-! The exact head at every key, evaluated from primitive reads without a loaded state. -/
namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def HeadLin (s : FState) (p : Path) : Prop :=
  ∀ h, s.headIs = some h → s.snapAt h p = s.head.get p

def HeadRefs (s : FState) (p : Path) : Prop :=
  KeyEnv.Inv (fun x => (s.env.ops[x]?).isSome = true) (s.head.get p).asLines

def headAll (fin : FState) (p : Path) (main : Array Nat) : FRC :=
  main.foldl (fun h i => fin.applyOwn i p h) (FRC.empty p)

theorem headApply_at (s : FState) (p : Path) (i : Nat) (S : FState.Shape s) :
    (s.headApply i).get p = s.applyOwn i p (s.head.get p) := by
  unfold FState.headApply
  rw [get_foldl_insert (fun q => s.applyOwn i q (s.head.get q))]
  split
  · rfl
  · next hn => exact (applyOwn_no_write s i p _ (S.1 p) hn).symm

theorem landHead_some (s : FState) (i : Nat) (ds : List Nat) (m : PMapF) :
    ∀ h, (s.landHead i ds m).2 = some h → h = i ∧ (s.landHead i ds m).1 = m := by
  unfold FState.landHead
  split
  · split
    · intro h hh; cases hh; exact ⟨rfl,rfl⟩
    · intro h hh; cases hh
  · split
    · intro h hh; cases hh; exact ⟨rfl,rfl⟩
    · intro h hh; cases hh
  · intro h hh; cases hh

theorem headLin_land {s t : FState} {i : Nat} (hl : s.land i = some t) (p : Path) : HeadLin t p := by
  obtain ⟨o,ho,_,_,rfl⟩ := FState.land_facts hl
  intro h hh
  obtain ⟨hh',hm⟩ := landHead_some s i o.deps (s.landMap i o.deps) h hh
  subst h
  change ((s.snaps.insert i (s.landMap i o.deps)).getD i {}).get p =
    (s.landHead i o.deps (s.landMap i o.deps)).1.get p
  rw [hm, Std.HashMap.getD_insert_self]

theorem headLin_submit {s t : FState} {o : CObj} (hs : s.submit o = some t)
    (p : Path) (H : HeadLin s p) : HeadLin t p := by
  have F := Mochi.Impl.Fast.submit_facts hs
  intro h hh
  rw [F.headIs] at hh
  unfold FState.snapAt
  rw [F.snaps,F.head]
  exact H h hh

theorem landHead_at (s : FState) (p : Path) (i : Nat) (ds : List Nat)
    (S : FState.Shape s) (H : HeadLin s p)
    (he : s.main.isEmpty = true → s.head.get p = FRC.empty p) :
    (s.landHead i ds (s.landMap i ds)).1.get p = s.applyOwn i p (s.head.get p) := by
  unfold FState.landHead
  split
  · next _ _ d h hhi =>
    split
    · next heq =>
      have eq : d = h := by simpa using heq
      subst h
      rw [landMap_at s S]
      change s.applyOwn i p (s.snapAt d p) = _
      rw [H d hhi]
    · exact headApply_at s p i S
  · next _ _ hhi =>
    split
    · next hem =>
      rw [landMap_at s S]
      change s.applyOwn i p (FRC.empty p) = _
      rw [he hem]
    · exact headApply_at s p i S
  · exact headApply_at s p i S
end Mochi.Disk
namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

theorem headRefs_submit {s t : FState} (O : OpInv s) (O2 : OpInv t)
    (ids : KeyEnv.EnvIds s.env) (p : Path) (H : HeadRefs s p) {o : CObj}
    (hs : s.submit o = some t) : HeadRefs t p := by
  have F := Mochi.Impl.Fast.submit_facts hs
  unfold HeadRefs
  rw [F.head]
  apply refs_mono H
  intro x hx
  obtain ⟨co,hco⟩ := Option.isSome_iff_exists.1 hx
  obtain ⟨c,oc,hoc,hm⟩ := O.prov x co hco
  rw [← ids x co hco, O2.reg c oc ((grow_submit hs).chg c oc hoc) co hm]
  rfl

theorem headAll_push (fin : FState) (p : Path) (main : Array Nat) (i : Nat) :
    headAll fin p (main.push i) = fin.applyOwn i p (headAll fin p main) := by
  simp [headAll]

set_option maxHeartbeats 1000000 in
theorem head_replays (fin : FState) (I : fin.Inv) (p : Path) :
    ∀ (rs : List (Record Cli.Hash)) (s : FState), rs.foldlM FState.replay s = .ok fin →
    OpInv s → KeyEnv.EnvIds s.env → FState.Shape s → HeadRefs s p → HeadLin s p →
    headAll fin p s.main = s.head.get p → headAll fin p fin.main = fin.head.get p
  | [],s,h,_,_,_,_,_,eq => by cases h; exact eq
  | r::rs,s,h,O,ids,S,H,L,eq => by
    have ht := tops_replays (r::rs) h
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hr : FState.replay s r with
    | error e => rw [hr] at h; cases h
    | ok t =>
      rw [hr] at h
      have gt := grow_replays rs h
      have gs := (grow_replay hr).1.trans gt
      have ids2 := KeyEnv.replay_ids ids hr
      cases r with
      | submit hh =>
        unfold FState.replay at hr
        cases ho : s.objs.getObj cobjC hh with
        | none => simp [ho] at hr
        | some o =>
          simp only [ho] at hr
          cases hs : s.submit o with
          | none => simp [hs] at hr
          | some s1 =>
            simp only [hs] at hr
            cases hr
            have O2 := opInv_submit I O hs (grow_beforeLog gt)
            apply head_replays fin I p rs _ h (O2.with_log _) ids2
              (show FState.Shape s1 from FState.Shape.submit S hs)
              (show HeadRefs s1 p from headRefs_submit O O2 ids p H hs)
              (show HeadLin s1 p from headLin_submit hs p L)
            have F := Mochi.Impl.Fast.submit_facts hs
            change headAll fin p s1.main = s1.head.get p
            rw [F.main,F.head]
            exact eq
      | land i =>
        unfold FState.replay at hr
        cases hl : s.land i with
        | none => simp [hl] at hr
        | some s1 =>
          simp only [hl] at hr
          cases hr
          obtain ⟨o,ho,_,_,he⟩ := FState.land_facts hl
          have hemp (hem : s.main.isEmpty = true) : s.head.get p = FRC.empty p := by
            have hm : s.main = #[] := Array.isEmpty_iff.1 hem
            rw [← eq,hm]
            rfl
          have hhead : s1.head.get p = s.applyOwn i p (s.head.get p) := by
            rw [he]
            exact landHead_at s p i o.deps S L hemp
          have hf := own_freeze I O ids gs ht ho p (s.head.get p) H
          have H2 : HeadRefs s1 p := by
            unfold HeadRefs
            rw [KeyEnv.land_env hl,hhead]
            exact hf.2
          apply head_replays fin I p rs _ h ((opInv_land O hl).with_log _) ids2
            (show FState.Shape s1 from FState.Shape.land S hl)
            (show HeadRefs s1 p from H2) (show HeadLin s1 p from headLin_land hl p)
          have hm : s1.main = s.main.push i := by rw [he]
          change headAll fin p s1.main = s1.head.get p
          rw [hm,headAll_push,eq,← hf.1,← hhead]

set_option maxHeartbeats 1000000 in
theorem headAll_load {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (p : Path) :
    headAll st p st.main = st.head.get p := by
  rw [loadB_eq] at hl
  obtain ⟨os,rs,_,_,_,hr⟩ := load_ok hl
  apply head_replays st I p rs _ hr
  · constructor
    · intro c o ho
      change ({} : Std.HashMap Nat CObj)[c]? = some o at ho
      simp at ho
    · intro x co ho
      change ({} : Std.HashMap Nat COp)[x]? = some co at ho
      simp at ho
  · intro x co ho
    change ({} : Std.HashMap Nat COp)[x]? = some co at ho
    simp at ho
  · constructor
    · intro q
      change FState.ShapeOK q (({} : PMapF).get q)
      rw [FState.empty_get]
      exact FState.shapeOK_empty q
    · intro c q
      change FState.ShapeOK q ((({} : Std.HashMap Nat PMapF).getD c {}).get q)
      simp only [Std.HashMap.getD_empty,FState.empty_get]
      exact FState.shapeOK_empty q
  · change KeyEnv.Inv _ (({} : PMapF).get p).asLines
    rw [FState.empty_get]
    cases p <;> exact KeyEnv.empty_inv _
  · intro h hh
    change none = some h at hh
    cases hh
  · change FRC.empty p = ({} : PMapF).get p
    exact (FState.empty_get p).symm

theorem headAll_eq_headFold (st : FState) (p : Path) : headAll st p st.main = headFold st p := by
  have he : ∀ (xs : List Nat) (X : FRC), FState.ShapeOK p X →
      xs.foldl (fun h i => st.applyOwn i p h) X =
        xs.foldl (fun h i => if p ∈ st.writesOf i then st.applyOwn i p h else h) X := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons i xs ih =>
      intro X hX
      simp only [List.foldl_cons]
      by_cases hw : p ∈ st.writesOf i
      · rw [if_pos hw]
        exact ih _ (FState.shapeOK_applyOwn st i p X)
      · rw [if_neg hw,applyOwn_no_write st i p X hX hw]
        exact ih X hX
  unfold headAll headFold
  simp only [← Array.foldl_toList]
  exact he st.main.toList (FRC.empty p) (FState.shapeOK_empty p)

/-- The head at every key, not only the tree key. -/
theorem headFold_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (p : Path) :
    headFold st p = st.head.get p := by
  rw [← headAll_eq_headFold]
  exact headAll_load hl I p
end Mochi.Disk
namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def ownHead (R : Rd) (i : Nat) (p : Path) (X : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree (topsOf R i) X
  | k :: ks => .lines (applyR R (lidsOf R i (k :: ks)) X.asLines)

def ownHeadLazy (R : Rd) (i : Nat) (p : Path) (X : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree (topsOf R i) X
  | k :: ks =>
    let ids := lidsOf R i (k :: ks)
    .lines (if ids.isEmpty then X.asLines else applyR R ids X.asLines)

theorem ownHeadLazy_eq (R : Rd) (i : Nat) (p : Path) (X : FRC) :
    ownHeadLazy R i p X = ownHead R i p X := by
  cases p with
  | nil => rfl
  | cons k ks =>
    simp only [ownHeadLazy,ownHead]
    cases hi : lidsOf R i (k::ks) with
    | nil => simp [applyR,FL.apply]
    | cons a ids => rfl
@[csimp] theorem ownHead_eq_lazy : @ownHead = @ownHeadLazy := by
  funext R i p X
  exact (ownHeadLazy_eq R i p X).symm

def headRead (R : Rd) (p : Path) : FRC :=
  R.main.foldl (fun h i => ownHead R i p h) (FRC.empty p)

theorem headRead_eq {R : Rd} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) (p : Path) :
    headRead R p = st.head.get p := by
  have hlL := hl
  rw [loadB_eq] at hlL
  have h2 := ofRd_agrees I (load_tidsDom hlL) hR
  have hE := KeyEnv.load_ids hlL
  have he : ∀ (xs : List Nat), (∀ i ∈ xs, st.changes.contains i = true) → ∀ X : FRC,
      xs.foldl (fun h i => ownHead R i p h) X = xs.foldl (fun h i => st.applyOwn i p h) X := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons i xs ih =>
      intro hr X
      simp only [List.foldl_cons]
      have ho : ownHead R i p X = applyOwnR (Rd2.ofRd R) i p X := by cases p <;> rfl
      rw [ho, applyOwnR_eq h2 hE (hr i (by simp)) p X]
      exact ih (fun j hj => hr j (by simp [hj])) _
  unfold headRead
  rw [hR.main, ← Array.foldl_toList,he st.main.toList I.mainReg]
  simpa only [headAll, ← Array.foldl_toList] using headAll_load hl I p

theorem headRead_congr (R S : Rd) (hm : R.main = S.main) (ho : R.obj = S.obj)
    (hop : R.op = S.op) (ha : R.anc = S.anc) (p : Path) : headRead R p = headRead S p := by
  have ht : tidsOf R = tidsOf S := by
    funext i
    simp only [tidsOf,ho]
  cases p with
  | nil => simp only [headRead,ownHead,topsOf,baseNilOf,hm,ho,ha,ht]
  | cons k ks => simp only [headRead,ownHead,lidsOf,applyR,Rd.envOf,hm,ho,hop,ha]
end Mochi.Disk
namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

theorem headRead_eq_of_reads {R : Rd} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    (hm : R.main = st.main) (ho : ∀ i, R.obj i = st.changes[i]?)
    (hop : ∀ x, R.op x = st.env.ops[x]?) (ha : ∀ x, R.anc x = st.env.anc[x]?) (p : Path) :
    headRead R p = st.head.get p := by
  rw [headRead_congr R (Rd.ofState st) hm (funext ho) (funext hop) (funext ha)]
  exact headRead_eq hl I (ofState_agrees st) p
end Mochi.Disk

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def headSelected (R : Rd) (p : Path) : FRC :=
  let writers := Std.HashSet.ofList (R.writers p)
  R.main.foldl (fun h i => if writers.contains i then ownHead R i p h else h) (FRC.empty p)

theorem headSelected_eq {R : Rd} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    (hm : R.main = st.main) (ho : ∀ i, R.obj i = st.changes[i]?)
    (hop : ∀ x, R.op x = st.env.ops[x]?) (ha : ∀ x, R.anc x = st.env.anc[x]?)
    (hw : ∀ p, R.writers p = (writersIx st).getD p []) (p : Path) :
    headSelected R p = st.head.get p := by
  have hlL := hl
  rw [loadB_eq] at hlL
  have h2 := ofRd_agrees I (load_tidsDom hlL) (ofState_agrees st)
  have hE := KeyEnv.load_ids hlL
  have hown (i : Nat) (hi : st.changes.contains i = true) (X : FRC) :
      ownHead R i p X = st.applyOwn i p X := by
    have hr : ownHead R i p X = ownHead (Rd.ofState st) i p X := by
      have ht : tidsOf R = tidsOf (Rd.ofState st) := by
        funext j
        simp only [tidsOf,ho,Rd.ofState]
      cases p <;> simp only [ownHead,topsOf,baseNilOf,ht,lidsOf,applyR,Rd.envOf,funext ho,funext hop,funext ha,Rd.ofState]
    rw [hr]
    have he : ownHead (Rd.ofState st) i p X = applyOwnR (Rd2.ofRd (Rd.ofState st)) i p X := by cases p <;> rfl
    rw [he,applyOwnR_eq h2 hE hi]
  have he : ∀ (xs : List Nat), (∀ i ∈ xs, st.changes.contains i = true) → ∀ X : FRC,
      FState.ShapeOK p X →
      xs.foldl (fun h i => if (Std.HashSet.ofList (R.writers p)).contains i then ownHead R i p h else h) X =
      xs.foldl (fun h i => st.applyOwn i p h) X := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons i xs ih =>
      intro hs X hX
      simp only [List.foldl_cons]
      have hi := hs i (by simp)
      have hx := FState.shapeOK_applyOwn st i p X
      by_cases hc : (Std.HashSet.ofList (R.writers p)).contains i = true
      · rw [if_pos hc,hown i hi X]
        exact ih (fun j hj => hs j (by simp [hj])) _ hx
      · have hn : p ∉ st.writesOf i := by
          intro hp
          obtain ⟨o,ho⟩ := FState.get_of_contains hi
          have hm := writer_of_write I ho hp
          have : (Std.HashSet.ofList (R.writers p)).contains i = true := by
            simpa only [Std.HashSet.contains_ofList,List.contains_iff_mem,hw p] using hm
          exact hc this
        rw [if_neg hc,applyOwn_no_write st i p X hX hn]
        exact ih (fun j hj => hs j (by simp [hj])) X hX
  unfold headSelected
  rw [hm,← Array.foldl_toList,he st.main.toList I.mainReg _ (FState.shapeOK_empty p)]
  simpa only [headAll,← Array.foldl_toList] using headAll_load hl I p
end Mochi.Disk

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def treeIdsCache (R : Rd) : Std.HashMap Nat (List Nat) :=
  KeyEnv.buildMap (fun i => some (tidsOf R i)) R.storeOrder.toList

def cachedTreeIds (R : Rd) (C : Std.HashMap Nat (List Nat)) (i : Nat) : List Nat :=
  match C[i]? with
  | some ids => ids
  | none => tidsOf R i

theorem cachedTreeIds_eq (R : Rd) : cachedTreeIds R (treeIdsCache R) = tidsOf R := by
  funext i
  have h := KeyEnv.buildMap_inv (fun j => some (tidsOf R j)) R.storeOrder.toList {}
    (fun _ => .inl (by simp)) i
  change (treeIdsCache R)[i]? = none ∨ (treeIdsCache R)[i]? = some (tidsOf R i) at h
  rcases h with h|h <;> simp only [cachedTreeIds,h]

def cachedTops (R : Rd) (C : Std.HashMap Nat (List Nat)) (i : Nat) : Array Tree.Op :=
  match R.obj i with
  | some o =>
    if o.edits.any (fun e => match e with | .tree .. => true | .line .. => false) then
      (treeExp (sortIds (((R.anc i).getD {}).toList.flatMap (cachedTreeIds R C))) (atKey o.edits [])).toArray
    else #[]
  | none => #[]

theorem cachedTops_eq (R : Rd) : cachedTops R (treeIdsCache R) = topsOf R := by
  funext i
  simp only [cachedTops,cachedTreeIds_eq,topsOf,baseNilOf]
  rfl

def headSelectedCached (R : Rd) : Path → FRC
  | [] =>
    let C := treeIdsCache R
    let writers := Std.HashSet.ofList (R.writers [])
    R.main.foldl (fun h i => if writers.contains i then FRC.applyTree (cachedTops R C i) h else h) (FRC.empty [])
  | k :: ks => headSelected R (k::ks)

theorem headSelectedCached_eq (R : Rd) (p : Path) : headSelectedCached R p = headSelected R p := by
  cases p with
  | nil => simp only [headSelectedCached,cachedTops_eq,headSelected,ownHead]
  | cons k ks => rfl
@[csimp] theorem headSelected_eq_cached : @headSelected = @headSelectedCached := by
  funext R p
  exact (headSelectedCached_eq R p).symm
end Mochi.Disk

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def headOpCache (R : Rd) (p : Path) : Std.HashMap Nat COp := keyCache R.obj R.writers p

def headOps (R : Rd) (C : Std.HashMap Nat COp) (x : Nat) : Option COp := C[x]?.or (R.op x)

theorem headOps_eq {R : Rd} {st : FState} (I : st.Inv)
    (ho : ∀ i, R.obj i = st.changes[i]?) (hop : ∀ x, R.op x = st.env.ops[x]?) (p : Path) :
    headOps R (headOpCache R p) = R.op := by
  have H : ∀ co ∈ ((R.writers p).flatMap fun c => (R.obj c).toList.flatMap fun o => objOpsAt o p),
      st.env.ops[co.id]? = some co := by
    intro co hc
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨o,ho',hc⟩ := List.mem_flatMap.1 hc
    have hh : st.changes[c]? = some o := (ho c).symm.trans (by simpa using ho')
    exact objOpsAt_reg I hh p co hc
  funext x
  unfold headOps headOpCache keyCache
  cases hc : (opsIndex _)[x]? with
  | none => rfl
  | some co =>
    have he := opsIndex_sub (fun x => st.env.ops[x]?) _ H x co hc
    simp only [Option.some_or]
    exact he.symm.trans (hop x).symm

@[noinline] def headWithOps (R : Rd) : Path → FRC
  | [] => headSelected R []
  | k::ks =>
    let C := headOpCache R (k::ks)
    headSelected {R with op := headOps R C} (k::ks)

theorem headWithOps_eq {R : Rd} {st : FState} (I : st.Inv)
    (ho : ∀ i, R.obj i = st.changes[i]?) (hop : ∀ x, R.op x = st.env.ops[x]?) (p : Path) :
    headWithOps R p = headSelected R p := by
  cases p with
  | nil => rfl
  | cons k ks => simp only [headWithOps,headOps_eq I ho hop]
end Mochi.Disk

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def hbRead (anc : Nat → Option NSet) (a b : COp) : Bool :=
  (a.chg == b.chg && a.pos < b.pos) || ((anc b.chg).getD {}).contains a.chg

def killFunctional (op : Nat → Option COp) (anc : Nat → Option NSet) (o : COp) (s : FL) (e : FEdge) : FL :=
  match e.2.1 with
  | .atom y => if (s.dels.getD y []).any (fun q => match op q with
      | some q => hbRead anc o q
      | none => false) then {s with dead := s.dead.insert (eKey e)} else s
  | _ => s

def stepFunctional (op : Nat → Option COp) (anc : Nat → Option NSet) (o : COp) (s : FL) : FL :=
  let s := {s with opsRev := o.id :: s.opsRev,has := s.has.insert o.id}
  match o.raw with
  | .ins u v =>
    let e₁ : FEdge := (u,.atom o.id,o.id,false)
    let e₂ : FEdge := (.atom o.id,v,o.id,true)
    let s := FL.addEdge (FL.addEdge {s with verts := s.verts.insert o.id} e₁) e₂
    killFunctional op anc o (killFunctional op anc o s e₁) e₂
  | .del x =>
    let s := {s with dels := s.dels.insert x (o.id :: s.dels.getD x [])}
    let ks := (s.inc.getD x []).filter fun e => match op e.creator with
      | some c => hbRead anc c o
      | none => false
    {s with dead := ks.foldl (fun d e => d.insert (eKey e)) s.dead}

def applyFunctional (op : Nat → Option COp) (anc : Nat → Option NSet) (ids : List Nat) (s : FL) : FL :=
  ids.foldl (fun s i => if s.has.contains i then s else match op i with
    | some o => stepFunctional op anc o s
    | none => s) s

theorem hbRead_eq (E : Env) (a b : COp) : hbRead (fun x => E.anc[x]?) a b = E.hb a b := by
  simp only [hbRead,Env.hb,Std.HashMap.getD_eq_getD_getElem?]

theorem killFunctional_eq (E : Env) (o : COp) (s : FL) (e : FEdge) :
    killFunctional (fun x => E.ops[x]?) (fun x => E.anc[x]?) o s e = FL.killIns E o s e := by
  simp only [killFunctional,FL.killIns,hbRead_eq]
  rfl

theorem stepFunctional_eq (E : Env) (o : COp) (s : FL) :
    stepFunctional (fun x => E.ops[x]?) (fun x => E.anc[x]?) o s = FL.step E o s := by
  simp only [stepFunctional,FL.step,killFunctional_eq,hbRead_eq]
  rfl

theorem applyFunctional_eq (E : Env) (ids : List Nat) (s : FL) :
    applyFunctional (fun x => E.ops[x]?) (fun x => E.anc[x]?) ids s = FL.apply E ids s := by
  simp only [applyFunctional,FL.apply,stepFunctional_eq]
  rfl

def ownFunctional (R : Rd) (i : Nat) (p : Path) (X : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree (topsOf R i) X
  | k::ks => .lines (applyFunctional R.op R.anc (lidsOf R i (k::ks)) X.asLines)

theorem ownFunctional_eq {R : Rd} {st : FState} (hE : KeyEnv.EnvIds st.env)
    (hop : ∀ x, R.op x = st.env.ops[x]?) (ha : ∀ x, R.anc x = st.env.anc[x]?)
    (i : Nat) (p : Path) (X : FRC) : ownFunctional R i p X = ownHead R i p X := by
  cases p with
  | nil => rfl
  | cons k ks =>
    simp only [ownFunctional,ownHead]
    congr 1
    rw [show R.op = (fun x => st.env.ops[x]?) from funext hop,
        show R.anc = (fun x => st.env.anc[x]?) from funext ha,applyFunctional_eq]
    have he : applyR R (lidsOf R i (k::ks)) X.asLines =
        applyR (Rd.ofState st) (lidsOf R i (k::ks)) X.asLines := by
      simp only [applyR,Rd.envOf,funext hop,funext ha,Rd.ofState]
    rw [he,applyR_eq (ofState_agrees st) hE]

def headFunctional (R : Rd) (p : Path) : FRC :=
  let writers := Std.HashSet.ofList (R.writers p)
  R.main.foldl (fun h i => if writers.contains i then ownFunctional R i p h else h) (FRC.empty p)

theorem headFunctional_eq {R : Rd} {st : FState} (hE : KeyEnv.EnvIds st.env)
    (hop : ∀ x, R.op x = st.env.ops[x]?) (ha : ∀ x, R.anc x = st.env.anc[x]?) (p : Path) :
    headFunctional R p = headSelected R p := by
  simp only [headFunctional,headSelected,ownFunctional_eq hE hop ha]


/-! ## The head's tree from the table beside the store (C31-G7-mapped-indexes)

`headSelected R []` decodes every change on main that writes the tree: +1,567 MB
and 9.6 s on a 1,175-landing clone of production, which is the mapped reader's
whole memory. `Disk/HeadTab.lean` keeps the covered prefix's tree ops on disk;
this is the call site. -/

/-- `headSelected` with the head's tree read from a table of the covered
prefix's ops and the changes after it folded on (`headTreeTab`); every other key,
and no table, is `headSelected` itself. -/
def headSelectedTab (tab : Option (Nat × Array Tree.Op)) (R : Rd) : Path → FRC
  | [] =>
    match tab with
    | some (base, tops) => headTreeTab R (Std.HashSet.ofList (R.writers [])) base tops
    | none => headSelected R []
  | k :: ks => headSelected R (k :: ks)

/-- `headSelected` at the tree path is `HeadTab`'s fold: `ownHead R i []` is
`FRC.applyTree (topsOf R i)`, which is `treeStep`. -/
theorem headSelected_treeFold (R : Rd) :
    headSelected R [] =
      treeFold R (Std.HashSet.ofList (R.writers [])) R.main.toList (FRC.empty []) := by
  unfold headSelected treeFold treeStep
  rw [← Array.foldl_toList]
  rfl

/-- **The table answers what `headSelected` answers**, given only that its ops
are the covered prefix's (`headTreeTab_eq`). -/
theorem headSelectedTab_eq {tab : Option (Nat × Array Tree.Op)} {R : Rd}
    (h : ∀ base tops, tab = some (base, tops) →
      tops = allTops R (Std.HashSet.ofList (R.writers [])) (R.main.toList.take base))
    (p : Path) : headSelectedTab tab R p = headSelected R p := by
  cases p with
  | nil =>
    cases htab : tab with
    | none => simp only [headSelectedTab, htab]
    | some bt =>
      obtain ⟨base, tops⟩ := bt
      simp only [headSelectedTab, htab]
      rw [headTreeTab_eq R _ base tops (h base tops htab), ← headSelected_treeFold]
  | cons k ks => rfl

#print axioms headSelected_treeFold
#print axioms headSelectedTab_eq

@[noinline] def headFast (R : Rd) : Path → FRC
  | [] => headSelected R []
  | k::ks =>
    let C := headOpCache R (k::ks)
    headFunctional {R with op := headOps R C} (k::ks)

theorem headFast_eq {R : Rd} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    (ho : ∀ i, R.obj i = st.changes[i]?) (hop : ∀ x, R.op x = st.env.ops[x]?)
    (ha : ∀ x, R.anc x = st.env.anc[x]?) (p : Path) : headFast R p = headSelected R p := by
  have hlL := hl
  rw [loadB_eq] at hlL
  have hE := KeyEnv.load_ids hlL
  cases p with
  | nil => rfl
  | cons k ks =>
    simp only [headFast,headOps_eq I ho hop]
    exact headFunctional_eq hE hop ha (k::ks)
end Mochi.Disk
