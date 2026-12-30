import Mochi.Foot.LocalQueryRR
import Mochi.Foot.SnapshotJoinMemo
import Mochi.Foot.TreeQueryFast
import Mochi.Foot.FlagReadsSparse
namespace Mochi.Foot.LocalRefreshPair
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Foot.TreeReadMap
set_option maxHeartbeats 2000000

abbrev PairIds := Option (List Nat) × Option (List Nat)

def material (cache : KeyCache) (R N : Rd) (n h f : Nat) : PairIds :=
  let p := fileKey f
  let m := SnapshotJoinMemo.table cache R p
  let old := if R.main.contains n then FRC.lines (m.getD n SnapshotJoinMemo.empty).value else FRC.empty p
  let new := if R.main.contains h then FRC.lines (m.getD h SnapshotJoinMemo.empty).value else FRC.empty p
  (readFlat N old.asLines,readFlat N new.asLines)

theorem material_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hr : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (g : Tree.Op → Tree.Op) (n h f : Nat) :
    material cache R (reader g R) n h f =
      (flatFileRd (reader g R) n f,flatFileRd (reader g R) h f) := by
  have one (i) : (if R.main.contains i then
      (snapshotMapKeys cache R (fileKey f)).getD i (FRC.empty (fileKey f)) else FRC.empty (fileKey f)) =
      readSnap (reader g R) i (fileKey f) := by
    rw [snapshotMapKeys_eq hl I hr cache hc,frozen_load hl I]
    unfold readSnap
    by_cases hi : R.main.contains i = true
    · have hm : i ∈ st.main.toList := by simpa [hr.main] using hi
      simpa only [TreeReadMap.reader,hi,ite_true,TreeReadMap.get, fileKey,TreeReadMap.mapKey] using (hr.snap i hm (fileKey f)).symm
    · simp only [TreeReadMap.reader,hi,Bool.false_eq_true,ite_false]
  have ht (i) : FRC.lines ((SnapshotJoinMemo.table cache R (fileKey f)).getD i SnapshotJoinMemo.empty).value =
      (snapshotMapKeys cache R (fileKey f)).getD i (FRC.empty (fileKey f)) :=
    SnapshotJoinMemo.table_get cache R _ _ i
  unfold material flatFileRd
  dsimp only
  rw [ht n,ht h,one n,one h]

-- Keep only the two requested line-ID lists; the historical FRC table dies
-- at each file, and overlapping base/target files replay only once.
def build (get : Nat → PairIds) (n h : Nat) (fs gs : List Nat) : TabI × TabI :=
  let m := KeyEnv.buildMap (fun f => some (get f)) (dedupH (fs ++ gs))
  let left := KeyEnv.buildMap (fun f => m[f]?.bind (fun x => x.1)) fs
  let right := KeyEnv.buildMap (fun f => m[f]?.bind (fun x => x.2)) gs
  (⟨n,left⟩,⟨h,right⟩)

theorem build_exact (N : Rd) (get : Nat → PairIds) (n h : Nat) (fs gs : List Nat)
    (hg : ∀ f, get f = (flatFileRd N n f,flatFileRd N h f)) :
    LocalFlatRead.Exact N (build get n h fs gs).1 ∧
      LocalFlatRead.Exact N (build get n h fs gs).2 := by
  let m := KeyEnv.buildMap (fun f => some (get f)) (dedupH (fs ++ gs))
  constructor
  · intro f ids hf
    change flatFileRd N n f = some ids
    have H := KeyEnv.buildMap_inv (fun f => m[f]?.bind (fun x => x.1)) fs {} (fun _ => .inl (by simp)) f
    change (KeyEnv.buildMap (fun f => m[f]?.bind (fun x => x.1)) fs)[f]? = some ids at hf
    change _ = none ∨ _ = m[f]?.bind (fun x => x.1) at H
    rcases H with H | H
    · have bad : some ids = none := hf.symm.trans H
      cases bad
    · have H' : some ids = _ := hf.symm.trans H
      cases hp : m[f]? with
      | none => simp [hp] at H'
      | some x =>
        have hv := KeyEnv.buildMap_inv (fun f => some (get f)) (dedupH (fs ++ gs)) {} (fun _ => .inl (by simp)) f
        change m[f]? = none ∨ m[f]? = some (get f) at hv
        have hx : x = get f := by simpa [hp] using hv
        simpa only [hp,hx,hg,Option.bind_some] using H'.symm
  · intro f ids hf
    change flatFileRd N h f = some ids
    have H := KeyEnv.buildMap_inv (fun f => m[f]?.bind (fun x => x.2)) gs {} (fun _ => .inl (by simp)) f
    change (KeyEnv.buildMap (fun f => m[f]?.bind (fun x => x.2)) gs)[f]? = some ids at hf
    change _ = none ∨ _ = m[f]?.bind (fun x => x.2) at H
    rcases H with H | H
    · have bad : some ids = none := hf.symm.trans H
      cases bad
    · have H' : some ids = _ := hf.symm.trans H
      cases hp : m[f]? with
      | none => simp [hp] at H'
      | some x =>
        have hv := KeyEnv.buildMap_inv (fun f => some (get f)) (dedupH (fs ++ gs)) {} (fun _ => .inl (by simp)) f
        change m[f]? = none ∨ m[f]? = some (get f) at hv
        have hx : x = get f := by simpa [hp] using hv
        simpa only [hp,hx,hg,Option.bind_some] using H'.symm

/-- Identical requested versions share flattening as well as historical replay. -/
def materialShared (cache : KeyCache) (R N : Rd) (n h f : Nat) : PairIds :=
  if n = h then
    let p := fileKey f
    let m := SnapshotJoinMemo.table cache R p
    let old := if R.main.contains n then FRC.lines (m.getD n SnapshotJoinMemo.empty).value else FRC.empty p
    let x := readFlat N old.asLines
    (x,x)
  else material cache R N n h f

theorem materialShared_eq (cache R N n h f) :
    materialShared cache R N n h f = material cache R N n h f := by
  unfold materialShared
  split
  · next he => subst h; rfl
  · rfl

def inodes (N : Rd) (i : Nat) : List Nat :=
  let tops := (readSnap N i treePath).treeOps.toList
  let fs : List (Nat × Path) := match TreeK.flatten ⟨tops⟩ with | none => [] | some t => liveFiles tops t
  fs.map (·.1)

def tables (cache : KeyCache) (R N : Rd) (n h : Nat) : TabI × TabI :=
  build (materialShared cache R N n h) n h (inodes N n) (inodes N h)

theorem tables_exact {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hr : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (g : Tree.Op → Tree.Op) (n h : Nat) :
    LocalFlatRead.Exact (reader g R) (tables cache R (reader g R) n h).1 ∧
      LocalFlatRead.Exact (reader g R) (tables cache R (reader g R) n h).2 :=
  build_exact _ _ n h _ _ (fun f => (materialShared_eq cache R (reader g R) n h f).trans
    (material_eq hl I hr cache hc g n h f))

@[noinline] def refreshWith (get : Nat → Nat → TabI × TabI) (cache : KeyCache) (N : Rd) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (ws : String) (json : Bool)
    (inp : InputB) (S : RdMachine.SnapF) (D : StoreRd) : Plan :=
  let req := ReqB.agent (.refresh ws json) inp
  let fallback := Thunk.mk fun _ => LocalRefreshResolveStream.inner cache prov rows now req S
  match rows with
  | none => fallback.get
  | some rs =>
    if prov && cachedGate cache N then
      match RefreshRd.early N (.refresh ws json) inp.base.toList with
      | some _ => fallback.get
      | none =>
        match Base.parse inp.base.toList with
        | some (.change n) =>
          match frontierRd N with
          | [h] =>
            let tabs := get n h
            let tn := tabs.1
            let th := tabs.2
            if (undecidedTab (some tn) N (some n) []).isEmpty &&
                (undecidedTab (some th) N (some h) []).isEmpty then
              match LocalQueryRefresh.flatPlan tn th N rs now ws json inp n h with
              | none => fallback.get
              | some p =>
                if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
                else LocalLand.inner none cache prov rows now req S
            else fallback.get
          | _ => fallback.get
        | _ => fallback.get
    else fallback.get

theorem refreshWith_eq (get : Nat → Nat → TabI × TabI) (cache N prov rows now ws json inp S D)
    (ht : ∀ n h, LocalFlatRead.Exact N (get n h).1 ∧ LocalFlatRead.Exact N (get n h).2) :
    refreshWith get cache N prov rows now ws json inp S D =
      LocalQueryRefresh.refresh cache N prov rows now ws json inp S D := by
  unfold refreshWith LocalQueryRefresh.refresh
  dsimp only
  simp only [LocalRefreshViews.undecided_eq _ _ (ht _ _).1,
    LocalRefreshViews.undecided_eq _ _ (ht _ _).2,
    LocalRefreshViews.undecided_eq _ _ (LocalFlatRead.build_exact _ _),
    LocalQueryRefresh.flatPlan_eq _ _ _ _ _ _ _ _ _ _ (ht _ _).1 (ht _ _).2,
    LocalQueryRefresh.flatPlan_eq _ _ _ _ _ _ _ _ _ _ (LocalFlatRead.build_exact _ _) (LocalFlatRead.build_exact _ _)]
  rfl

#print axioms material_eq
#print axioms build_exact
#print axioms tables_exact
#print axioms refreshWith_eq
end Mochi.Foot.LocalRefreshPair

namespace Mochi.Foot.LocalRRPair
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Foot.TreeReadMap
set_option maxHeartbeats 2000000

/-- Local requests retain only the roots they actually ask for. Share the
existing preparation and grouped predecessor producer, with the old reader equality. -/
@[noinline] def prepare (D : RdTables) (tm : Option Mmap) : LocalLandQueries.Prepared :=
  let data := LocalLand.fusedData D tm
  ⟨{data.store with reads := TreeQueryReader.known data.store.reads},data.keys,
    TreeQueryFast.reader data.keys data.store.reads⟩

theorem prepare_eq (D : RdTables) (tm : Option Mmap) :
    prepare D tm = LocalRRQueries.prepare D tm := by
  simp only [prepare,LocalRRQueries.prepare,TreeQueryFast.reader_eq,TreeQuerySnapshots.reader_eq_raw]

/-- Use the public bounded join reader only for file keys; compact tree roots stay shared. -/
def fileReader (cache : KeyCache) (R N : Rd) : Rd :=
  let K := SnapshotJoinMemo.reader cache R
  {N with snap := fun i p => match p with
    | [] => N.snap i []
    | _::_ => K.snap i p}

theorem fileReader_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hr : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (g : Tree.Op → Tree.Op) :
    fileReader cache R (reader g R) = reader g R := by
  unfold fileReader
  rw [SnapshotJoinMemo.reader_eq cache hl I hr hc]
  dsimp only
  unfold reader
  dsimp only
  congr 1
  funext i p
  cases p <;> rfl

def files (P : LocalLandQueries.Prepared) : LocalLandQueries.Prepared :=
  {P with queries := fileReader P.keys P.source.reads P.queries}

theorem files_eq {P : LocalLandQueries.Prepared} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hs : P.source.Agrees st)
    (hc : P.keys.Valid P.source.reads) (g : Tree.Op → Tree.Op)
    (hq : P.queries = reader g P.source.reads) : files P = P := by
  have he : fileReader P.keys P.source.reads P.queries = P.queries := by
    rw [hq]; exact fileReader_eq hl I hs.reads P.keys hc g
  unfold files
  rw [he]

def inner (P : LocalLandQueries.Prepared) (prov : Bool)
    (rs : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.refresh ws j) inp =>
    LocalRefreshPair.refreshWith (LocalRefreshPair.tables P.keys P.source.reads P.queries)
      P.keys P.queries prov rs now ws j inp S P.source
  | _ => LocalQueryRR.inner P prov rs now req S

theorem inner_eq {P : LocalLandQueries.Prepared} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hs : P.source.Agrees st)
    (hc : P.keys.Valid P.source.reads) (g : Tree.Op → Tree.Op)
    (hq : P.queries = reader g P.source.reads) (prov rs now req S) :
    inner P prov rs now req S = LocalQueryRR.inner P prov rs now req S := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd
    case refresh ws j =>
      change LocalRefreshPair.refreshWith _ _ _ _ _ _ _ _ _ _ _ = _
      dsimp only [LocalQueryRR.inner]
      rw [hq]
      apply LocalRefreshPair.refreshWith_eq
      intro n h
      exact LocalRefreshPair.tables_exact hl I hs.reads P.keys hc g n h
    all_goals rfl

@[noinline] def entry (P : LocalLandQueries.Prepared) (objects : Thunk ByteArray) (lb : ByteArray)
    (prov : Bool) (rs : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) : Plan :=
  let S := LocalLandQueries.snapshot P objects lb
  let Q : StoreRd := {P.source with reads := P.queries}
  ResolveSidesRd.addB req (.ok Q)
    (ResolveSeen.reads req (.ok Q) (ResolveAtomic.guardB req (inner P prov rs now req S)))

theorem entry_eq {P : LocalLandQueries.Prepared} {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv) (hs : P.source.Agrees st)
    (hc : P.keys.Valid P.source.reads) (g : Tree.Op → Tree.Op)
    (hq : P.queries = reader g P.source.reads) (prov rs now req) :
    entry P objects lb prov rs now req = LocalQueryRR.entry P objects lb prov rs now req := by
  unfold entry LocalQueryRR.entry
  dsimp only
  rw [inner_eq hl I hs hc g hq]

@[noinline] def plan (P : LocalLandQueries.Prepared) (objects : Thunk ByteArray) (lb : ByteArray)
    (prov : Bool) (now : Nat) (req : ReqB) : Plan :=
  let Q := LocalQueryRR.reuse (files P)
  let Q := {Q with queries := LocalQueryCache.reader Q.queries req}
  entry Q objects lb prov (LocalQueryRR.rows Q req) now req

theorem plan_eq {P : LocalLandQueries.Prepared} {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv) (hs : P.source.Agrees st)
    (hc : P.keys.Valid P.source.reads) (g : Tree.Op → Tree.Op)
    (hq : P.queries = reader g P.source.reads) (prov now req) :
    plan P objects lb prov now req = LocalQueryRR.plan P objects lb prov now req := by
  unfold plan LocalQueryRR.plan
  dsimp only
  simp only [LocalQueryCache.reader_eq,LocalQueryRR.reuse_eq,files_eq hl I hs hc g hq]
  exact entry_eq hl I hs hc g hq prov _ now req

theorem plan_cold_eq (hF : NoCollisionF) (hR : NoCollisionR)
    {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm) (prov : Bool)
    (hp : prov = true → ∃ rd, Twin ⟨objects.get.toList,lb.toList⟩ rd)
    (now : Nat) (req : ReqB) (hn : isLand req = false) :
    plan (LocalRRQueries.prepare D tm) objects lb prov now req =
      clientPlanTab none false none now req (clientSnap D objects lb) := by
  have hs := LocalRRQueries.source_agrees hl I hD hT
  have hc := LocalRRQueries.keys_valid D tm
  have hq := LocalRRQueries.queries_eq hl I hD hT
  rw [plan_eq hl I hs hc _ hq,LocalQueryRR.plan_prepare_eq]
  exact LocalQueryRR.plan_eq hF hR hl I hD hT prov hp now req hn

theorem prepared_cold_eq (hF : NoCollisionF) (hR : NoCollisionR)
    {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm) (prov : Bool)
    (hp : prov = true → ∃ rd, Twin ⟨objects.get.toList,lb.toList⟩ rd)
    (now : Nat) (req : ReqB) (hn : isLand req = false) :
    plan (prepare D tm) objects lb prov now req =
      clientPlanTab none false none now req (clientSnap D objects lb) := by
  rw [prepare_eq]
  exact plan_cold_eq hF hR hl I hD hT prov hp now req hn

#print axioms prepare_eq
#print axioms prepared_cold_eq
#print axioms plan_cold_eq
#print axioms fileReader_eq
#print axioms files_eq
#print axioms inner_eq
#print axioms entry_eq
#print axioms plan_eq
end Mochi.Foot.LocalRRPair
