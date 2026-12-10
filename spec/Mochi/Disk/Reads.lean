import Mochi.Disk.IxFile
import Mochi.Hot.Index
import Mochi.Hot.PastCk

/-!
# C27 S1c: store order, main, writers and the past, from the index

Each read here is a function of the files (the object bytes and the index built
from the log), proved equal to the loaded state's after `FState.loadB`:

* `orderD` (read 2): the store order is the index's ids (`storeOrder_eqD`);
  `mainD`: main is the log's landed ids (`main_eqD`).
* `depsD`: a change's dependencies through `changeAt` are `depsOf st`.
* `writersD` (read 3): a key's writers are mochid2's `writersIx st`
  (`writersD_eq`).
* `pastD`, `ordOKD` (read 6): the past of a change and the store-order check are
  `pastOf (depsOf st) st.storeOrder` and `ordOK st` (`pastD_eq`, `ordOKD_eq`), so
  `inPastQ` through them is `reachB` on the store's dependency pairs
  (`inPastD_eq`, by `pastQ_eq`).
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Codec Mochi.Impl.Agent

/-! ## Order and main through replay -/

/-- The id a `land` record lands. -/
def landId : Record Cli.Hash → Option ChangeId
  | .land c => some c
  | .submit _ => none

theorem submit_order {o : CObj} {st s : FState} (h : st.submit o = some s) :
    s.storeOrder = st.storeOrder.push o.id ∧ s.main = st.main := by
  unfold FState.submit at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem land_order {i : ChangeId} {st s : FState} (h : st.land i = some s) :
    s.storeOrder = st.storeOrder ∧ s.main = st.main.push i := by
  unfold FState.land at h
  cases ho : st.changes[i]? with
  | none => simp [ho] at h
  | some o =>
    simp only [ho, Option.bind_some, bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl⟩

theorem order_replay : ∀ (rs : List (Record Cli.Hash)) (st st' : FState),
    rs.foldlM FState.replay st = .ok st' →
      st'.storeOrder.toList = st.storeOrder.toList ++ (rs.filterMap (subObj st.objs)).map (·.id) ∧
      st'.main.toList = st.main.toList ++ rs.filterMap landId
  | [], st, st', h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | r :: rs, st, st', h => by
    have h0 := h
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hr : FState.replay st r with
    | error e => rw [hr] at h; cases h
    | ok t =>
    rw [hr] at h
    obtain ⟨ho, hm⟩ := order_replay rs t st' h
    cases r with
    | land c =>
      unfold FState.replay at hr
      simp only [bind, Except.bind] at hr
      cases hl : st.land c with
      | none => rw [hl] at hr; cases hr
      | some s =>
      rw [hl] at hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      subst hr
      obtain ⟨e1, e2⟩ := land_order hl
      have eo := (land_changes hl).2
      simp only at ho hm eo
      rw [ho, hm, e1, e2, eo]
      simp [List.filterMap_cons, subObj, landId]
    | submit hh =>
      unfold FState.replay at hr
      simp only [bind, Except.bind] at hr
      cases hg : st.objs.getObj cobjC hh with
      | none => rw [hg] at hr; cases hr
      | some o =>
      rw [hg] at hr
      simp only at hr
      cases hs : st.submit o with
      | none => rw [hs] at hr; cases hr
      | some s =>
      rw [hs] at hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      subst hr
      obtain ⟨e1, e2⟩ := submit_order hs
      have eo := (submit_changes hs).2.2
      simp only at ho hm eo
      rw [ho, hm, e1, e2, eo]
      simp [List.filterMap_cons, subObj, landId, hg]

/-- The submitted changes of the files, in order. -/
def subsSpec (fs : List Bytes) (rs : List (Record Cli.Hash)) : List CObj :=
  rs.filterMap fun r => match r with
    | .submit h => (fs.find? (fun b => objHash b = h)).bind cobjC.decode
    | .land _ => none

theorem order_load {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) :
    st.storeOrder.toList = (subsSpec (readFrames o).1 ((readRecords Codec.bytes l).1.getD [])).map (·.id) ∧
    st.main.toList = ((readRecords Codec.bytes l).1.getD []).filterMap landId := by
  unfold FState.load at h
  rcases hf : readFrames o with ⟨fs, otail⟩
  rcases hrr : readRecords Codec.bytes l with ⟨rs?, ok⟩
  simp only [hf, hrr] at h
  cases ht : otail.isEmpty <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  cases ho : fs.foldlM (fun s b => (FObjs.put b s).map (·.2)) {} with
  | none => simp [ho] at h
  | some os =>
  simp only [ho] at h
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  cases hrs : rs? with
  | none => simp [hrs] at h
  | some rs =>
  simp only [hrs] at h
  obtain ⟨e1, e2⟩ := order_replay rs _ st h
  rw [e1, e2]
  simp only [Option.getD_some]
  refine ⟨?_, by rfl⟩
  show ([] : List ChangeId) ++ _ = _
  rw [List.nil_append]
  unfold subsSpec
  congr 2
  funext r
  cases r with
  | submit hh => exact getObj_table ho hh
  | land _ => rfl

/-! ## The index's ids are the store order -/

theorem ixWith_ids {ob : ByteArray} {L : List (Cli.Hash × Nat × Nat)} {fs : List Bytes}
    (hL : LOK ob L fs) : ∀ rs : List (Record Cli.Hash),
      (ixWith ob L rs).map (·.1) = (subsSpec fs rs).map (·.id)
  | [] => rfl
  | r :: rs => by
    have ih := ixWith_ids hL rs
    unfold ixWith subsSpec at ih ⊢
    cases r with
    | land c => simpa only [List.filterMap_cons] using ih
    | submit h =>
      simp only [List.filterMap_cons]
      have hf := hL.find h
      cases hl : L.find? (·.1 == h) with
      | none =>
        rw [hl] at hf
        simp only [Option.map_none] at hf
        rw [← hf]
        simpa using ih
      | some x =>
        rw [hl] at hf
        simp only [Option.map_some] at hf
        rw [← hf]
        simp only [Option.bind_some]
        rw [objAt_slice]
        cases cobjC.decode (slice ob x) with
        | none => simpa using ih
        | some o => simp [ih]

/-- The index of the files. -/
def ixL (ob lb : ByteArray) : List (ChangeId × Nat × Nat) :=
  ixOf ob ((readRecords Codec.bytes lb.toList).1.getD [])

/-- **Read 2: the store order** is the index's ids. -/
def orderD (ix : List (ChangeId × Nat × Nat)) : List ChangeId := ix.map (·.1)

/-- Main: the log's landed ids. -/
def mainD (lb : ByteArray) : List ChangeId := ((readRecords Codec.bytes lb.toList).1.getD []).filterMap landId

theorem storeOrder_eqD {ob lb : ByteArray} {st : FState} (h : FState.loadB ob lb = .ok st) :
    orderD (ixL ob lb) = st.storeOrder.toList := by
  rw [loadB_eq] at h
  rw [(order_load h).1]
  exact ixWith_ids (LOK_base ob) _

theorem main_eqD {ob lb : ByteArray} {st : FState} (h : FState.loadB ob lb = .ok st) :
    mainD lb = st.main.toList := by
  rw [loadB_eq] at h
  rw [(order_load h).2]; rfl

/-! ## Dependencies, writers, the past -/

/-- A change's dependencies, through the index. -/
def depsD (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) (i : ChangeId) : List ChangeId :=
  ((changeAt ob ix i).map (·.deps)).getD []

theorem depsD_eq {ob lb : ByteArray} {st : FState} (h : FState.loadB ob lb = .ok st) :
    depsD ob (ixL ob lb) = depsOf st := by
  funext i
  unfold depsD depsOf ixL
  rw [changeAt_eq h]

/-- One step of the writers index, reading the change through the index. -/
def writersStepD (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) (i : ChangeId)
    (m : Std.HashMap Path (List ChangeId)) : Std.HashMap Path (List ChangeId) :=
  match changeAt ob ix i with
    | some o => ((Mochi.Forge.Thin.expandT o).writes.eraseDups).foldl (fun m p => m.insert p (i :: m.getD p [])) m
    | none => m

/-- **Read 3: each key's writers**, one change read at a time. -/
def writersD (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) : Std.HashMap Path (List ChangeId) :=
  (orderD ix).foldr (writersStepD ob ix) {}

theorem writersD_eq {ob lb : ByteArray} {st : FState} (h : FState.loadB ob lb = .ok st) :
    writersD ob (ixL ob lb) = writersIx st := by
  have hs : writersStepD ob (ixL ob lb) = writersStep st := by
    funext i m
    unfold writersStepD writersStep ixL
    rw [changeAt_eq h]
    cases st.changes[i]? <;> rfl
  unfold writersD writersIx
  rw [hs, storeOrder_eqD h, Array.foldr_toList]

/-- **Read 6: the past of `a`**, one backward pass over the index. -/
def pastD (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) (a : ChangeId) : Std.HashSet ChangeId :=
  pastOf (depsD ob ix) (orderD ix) a

/-- The store-order check, through the index. -/
def ordOKD (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) : Bool :=
  ordGo (depsD ob ix) {} (orderD ix)

theorem pastD_eq {ob lb : ByteArray} {st : FState} (h : FState.loadB ob lb = .ok st) (a : ChangeId) :
    pastD ob (ixL ob lb) a = pastOf (depsOf st) st.storeOrder.toList a := by
  unfold pastD; rw [depsD_eq h, storeOrder_eqD h]

theorem ordOKD_eq {ob lb : ByteArray} {st : FState} (h : FState.loadB ob lb = .ok st) :
    ordOKD ob (ixL ob lb) = ordOK st := by
  unfold ordOKD ordOK; rw [depsD_eq h, storeOrder_eqD h]

/-- **Is `b` in the past of `a`**, through the index (when the order checks out),
is `reachB` on the store's dependency pairs. -/
theorem inPastD_eq {ob lb : ByteArray} {st : FState} (h : FState.loadB ob lb = .ok st) (I : st.Inv)
    {a : ChangeId} (ha : a ∈ st.storeOrder.toList) :
    inPastQ st a (if ordOKD ob (ixL ob lb) then some (pastD ob (ixL ob lb) a) else none) =
      reachB (depPairs (Forge.Thin.storeOfT st)) a := by
  rw [ordOKD_eq h, pastD_eq h]
  exact pastQ_eq I ha

end Mochi.Disk
