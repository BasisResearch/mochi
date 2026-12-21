import Mochi.Foot.ReplyTabPlan

/-! A land's head and historical tree reads share the expansion of each
change. In particular, the ordered tree pasts are constructed once. The
compact object and ancestor readers are unchanged. Non-tree snapshots use
the original compact snapshot fold. No equality check on entire past lists
and no identity-only reuse is needed. -/
namespace Mochi.Foot.LandTreeMemo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

@[noinline] def ops (Q : Rd) : Thunk (Std.HashMap Nat (Thunk (Array Tree.Op))) := Thunk.mk fun _ =>
  let ids := treeIdsCache Q
  let get := fun i => some (Thunk.mk fun _ => cachedTops Q ids i)
  KeyEnv.buildMap get Q.main.toList

theorem ops_eq (Q : Rd) : (ops Q).get =
    KeyEnv.buildMap (fun i => some (Thunk.mk fun _ => cachedTops Q (treeIdsCache Q) i)) Q.main.toList := rfl

def lookup (Q : Rd) (memo : Thunk (Std.HashMap Nat (Thunk (Array Tree.Op))))
    (i : Nat) : Array Tree.Op :=
  match memo.get[i]? with
    | some t => t.get
    | none => cachedTops Q (treeIdsCache Q) i

theorem lookup_eq (Q : Rd) : lookup Q (ops Q) = topsOf Q := by
  funext i
  let get := fun i => some (Thunk.mk fun _ => cachedTops Q (treeIdsCache Q) i)
  let memo := KeyEnv.buildMap get Q.main.toList
  have h := KeyEnv.buildMap_inv get Q.main.toList {} (fun _ => .inl (by simp)) i
  change memo[i]? = none ∨ memo[i]? = get i at h
  change (match memo[i]? with
    | some t => t.get
    | none => cachedTops Q (treeIdsCache Q) i) = topsOf Q i
  rcases h with h | h
  · rw [h,cachedTops_eq]
  · rw [h]
    exact congrFun (cachedTops_eq Q) i

def head (Q : Rd) (get : Nat → Array Tree.Op) : FRC :=
  let writers := Std.HashSet.ofList (Q.writers [])
  Q.main.foldl (fun h i => if writers.contains i then FRC.applyTree (get i) h else h) (FRC.empty [])

theorem head_eq (Q : Rd) (get : Nat → Array Tree.Op) (he : get = topsOf Q) :
    head Q get = headSelected Q [] := by
  simp only [head,headSelected,ownHead,he]

def own (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op)
    (i : Nat) (p : Path) (X : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree (get i) X
  | _ :: _ => snapshotOwnKeys cache R i p X

theorem own_eq (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op)
    (he : get = topsOf (snapshotTreeReader cache R)) (i p X) :
    own cache R get i p X = snapshotOwnKeys cache R i p X := by
  cases p <;> simp only [own,snapshotOwnKeys,he]

def step (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op) (p : Path)
    (writers : Std.HashSet Nat) (m : Std.HashMap Nat FRC) (i : Nat) : Std.HashMap Nat FRC :=
  let X := snapshotMerge R p (fun d => m.getD d (FRC.empty p)) (cachedDeps cache R i)
  m.insert i (if writers.contains i then own cache R get i p X else X)

theorem step_eq (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op)
    (he : get = topsOf (snapshotTreeReader cache R)) (p writers m i) :
    step cache R get p writers m i = snapshotStepKeys cache R p writers m i := by
  simp only [step,snapshotStepKeys,own_eq cache R get he]

def table (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op) (p : Path) : Std.HashMap Nat FRC :=
  let writers := Std.HashSet.ofList (R.writers p)
  R.main.toList.foldl (step cache R get p writers) {}

theorem table_eq (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op)
    (he : get = topsOf (snapshotTreeReader cache R)) (p : Path) :
    table cache R get p = snapshotMapKeys cache R p := by
  have hs : step cache R get p = snapshotStepKeys cache R p := by
    funext writers m i
    exact step_eq cache R get he p writers m i
  simp only [table,snapshotMapKeys,hs]

@[noinline] def reader (cache : KeyCache) (R : Rd) : Rd :=
  let Q := snapshotTreeReader cache R
  let memo := ops Q
  let get := lookup Q memo
  let root := Thunk.mk fun _ => head Q get
  {R with
    head := fun p => if p = treePath then root.get else R.head p
    snap := fun i p => if R.main.contains i then
      (table cache R get p).getD i (FRC.empty p) else R.snap i p}

theorem reader_eq (cache : KeyCache) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (hc : cache.Valid R) : reader cache R = R := by
  have hh : head (snapshotTreeReader cache R) (lookup (snapshotTreeReader cache R) (ops (snapshotTreeReader cache R))) = R.head treePath := by
    rw [head_eq _ _ (lookup_eq _),snapshotTreeReader_eq cache R hc,head_treeObjects]
    exact (headSelected_eq hl I hR.main hR.obj hR.op hR.anc hR.writers []).trans (hR.head []).symm
  have ht (p) : table cache R (lookup (snapshotTreeReader cache R) (ops (snapshotTreeReader cache R))) p = snapshotMapKeys cache R p :=
    table_eq cache R _ (lookup_eq _) p
  have hhead : (fun p => if p = treePath then
      (Thunk.mk fun _ => head (snapshotTreeReader cache R) (lookup (snapshotTreeReader cache R) (ops (snapshotTreeReader cache R)))).get else R.head p) = R.head := by
    funext p
    by_cases hp : p = treePath <;> simp [hp,Thunk.get,hh]
  unfold reader
  simp only [hhead,ht]
  exact snapshotKeysReader_eq hl I hR cache hc

def snapshot (cache : KeyCache) (S : RdMachine.SnapF) : RdMachine.SnapF :=
  {S with rd := S.rd.map fun D => {D with reads := reader cache D.reads}}

theorem snapshot_eq (cache : KeyCache) (S : RdMachine.SnapF) (T : SnapT)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) : snapshot cache S = S := by
  unfold snapshot
  cases hr : S.rd with
  | error e => simp only [hr,Except.map]; cases S; simp_all
  | ok D =>
    obtain ⟨ho,hot,hlog,hreads,hload⟩ := h
    cases hs : T.st with
    | error e => rw [hr,hs] at hreads; exact hreads.elim
    | ok st =>
      rw [hr,hs] at hreads
      simp only [hr,Except.map]
      rw [reader_eq cache (hload st hs) (I st hs) hreads.reads (hc D hr)]
      cases S
      simp_all

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.land ..) inp =>
    let U := snapshot cache S
    let V : RdMachine.SnapF := {U with rd := U.rd.map fun D => requestStore (WriteTreeMemo.store inp D)}
    let base := LandBase.select tab cache V inp
    ReplyTabPlan.nativePlan base cache prov rows now req V
  | _ => RdMachine.planBoundedReads tab cache prov rows now req S

theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = ReplyTabPlan.plan tab cache prov rows now req S := by
  cases req with
  | other r => simp only [plan,ReplyTabPlan.plan]
  | agent cmd inp =>
    cases cmd <;> simp only [plan,ReplyTabPlan.plan]
    case land ws ag it rd j =>
      rw [snapshot_eq cache S T h I hc,RdMachine.keyLandSnapshot_eq cache S T h I hc]
      simp only [WriteTreeMemo.store_eq, RdMachine.memoSnapshotFor_eq S T h I]
      have hbase := LandBase.select_ok tab cache S T inp h I hc ht
      have he := (ReplyTabPlan.plan_sound _ cache prov rows now
        (.agent (.land ws ag it rd j) inp) S T h I hc hbase).trans
        (ReplyTabPlan.plan_sound tab cache prov rows now _ S T h I hc ht).symm
      simpa only [ReplyTabPlan.plan, RdMachine.keyLandSnapshot_eq cache S T h I hc,
        WriteTreeMemo.store_eq, RdMachine.memoSnapshotFor_eq S T h I] using he

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [plan_eq tab cache prov rows now req S T h I hc ht]
  exact ReplyTabPlan.plan_sound tab cache prov rows now req S T h I hc ht

#print axioms ops_eq
#print axioms lookup_eq
#print axioms head_eq
#print axioms own_eq
#print axioms step_eq
#print axioms table_eq
#print axioms reader_eq
#print axioms snapshot_eq
#print axioms plan_eq
#print axioms plan_sound
end Mochi.Foot.LandTreeMemo
