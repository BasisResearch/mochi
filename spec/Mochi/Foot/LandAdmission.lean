import Mochi.Foot.PackedKeys
import Mochi.Foot.RequiredMergeQuery
import Mochi.Foot.SavedBasis

/-! Keep the footprint daemon's admission checks out of the expanded key cache.
On a cold numbered base the early tree check only needs paths and a size bound. -/
namespace Mochi.Foot.LandAdmission
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open PackedKeys RequiredMerge

def deps (cells : Cells) (R : Rd) (i : Nat) : List Nat :=
  match cells[i]? with
  | some x => x.payload.deps
  | none => readDeps R i

theorem deps_eq (c : Cells) (R : Rd) : deps c R = cachedDeps (cache c) R := by
  funext i
  simp only [deps, cachedDeps, cache, Std.HashMap.getElem?_map]
  cases c[i]? with
  | none => rfl
  | some x => simp only [Option.map_some, x.value_eq, decode]

def frontier (c : Cells) (R : Rd) : List ChangeId :=
  let used : Std.HashSet ChangeId := R.main.foldl (fun s i =>
    (deps c R i).foldl (fun s d => s.insert d) s) {}
  R.main.toList.filter (!used.contains ·)

theorem frontier_cached (c : Cells) (R : Rd) :
    frontier c R = cachedFrontier (cache c) R := by
  rw [frontier, deps_eq]
  rfl

theorem frontier_eq (c : Cells) (R : Rd) (h : (cache c).Valid R) :
    frontier c R = frontierRd R := by
  rw [frontier_cached, cached_frontier _ _ h]

/-- Only a legacy base or a multi-head publisher can require a pinned-tree read.
Keep both the reader and its cache behind this branch. -/
def check (keys : Thunk KeyCache) (R : Rd) (cmd : ACmd) (base : Bytes)
    (fr : List Nat) (evidence : ByteArray) : Option Resp :=
  if legacyHead cmd base || (publisher cmd && multi fr) then
    queryRefusal keys.get R cmd base fr evidence
  else none

theorem check_eq (keys : Thunk KeyCache) (R : Rd) (cmd : ACmd) (base : Bytes)
    (fr : List Nat) (evidence : ByteArray) :
    check keys R cmd base fr evidence = queryRefusal keys.get R cmd base fr evidence := by
  unfold check
  split
  · rfl
  · next h =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    simp [queryRefusal, readRefusal, requiredAt, h.1, h.2, refusal]

def admission (c : Cells) (keys : Thunk KeyCache) (R : Rd) (cmd : ACmd)
    (base : Bytes) (evidence : ByteArray) : Option Resp :=
  if legacyHead cmd base || publisher cmd then
    check keys R cmd base (frontier c R) evidence
  else none

theorem admission_eq (c : Cells) (keys : Thunk KeyCache) (hk : keys.get = cache c)
    (R : Rd) (cmd : ACmd) (base : Bytes) (evidence : ByteArray) :
    admission c keys R cmd base evidence =
      queryRefusal keys.get R cmd base (cachedFrontier keys.get R) evidence := by
  rw [admission, ← check_eq]
  split
  · rw [frontier_cached, hk]
  · next h =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    simp [check, h.1, h.2]

abbrev Measure := List String × Nat

def measure (x : List String × ByteArray) : Measure := (x.1, x.2.size)

def charge (total : Nat) (x : Measure) : Nat :=
  total + x.2 + x.1.foldl (fun z s => z + s.utf8ByteSize + 32) 64

def select (cap : Nat) (xs : List Measure) : Option (List (List String)) :=
  if xs.foldl charge 0 > cap then none else some (xs.map Prod.fst)

def joinedSize : List ByteArray → Nat
  | [] => 0
  | b :: bs => bs.foldl (fun n a => n + 1 + a.size) b.size

theorem joinGo_size (bs : List ByteArray) (acc : ByteArray) :
    (joinGo acc bs).size = bs.foldl (fun n a => n + 1 + a.size) acc.size := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih => simp only [joinGo, ih, List.foldl_cons, ByteArray.size_append, ByteArray.size_push]

theorem joinedSize_eq (bs : List ByteArray) : joinedSize bs = (joinBA bs).size := by
  cases bs with
  | nil => rfl
  | cons b bs => exact (joinGo_size bs b).symm

/-- Release each file's line bytes before scanning the next file. Keep the
path and the exact joined byte count, including inter-line newlines. -/
def scan (R : Rd) (get : Path → FRC) (fs : List (Nat × List String)) : Option (List Measure) :=
  fs.mapM fun x => (fileLinesARd R (get (fileKey x.1))).map fun ls =>
    (x.2, joinedSize (ls.map Prod.snd))

theorem scan_eq (R : Rd) (get : Path → FRC) (fs : List (Nat × List String)) :
    scan R get fs = (fs.mapM fun x => (fileLinesARd R (get (fileKey x.1))).map fun ls =>
      (x.2, joinBA (ls.map Prod.snd))).map (List.map measure) := by
  induction fs with
  | nil => rfl
  | cons x fs ih =>
    simp only [scan, List.mapM_cons] at ih ⊢
    rw [ih]
    cases fileLinesARd R (get (fileKey x.1)) <;> simp [joinedSize_eq, Function.comp_def, measure, Option.bind_map]

def paths (cap : Nat) (R : Rd) (get : Path → FRC) : Option (List (List String)) := do
  let tops := (get treePath).treeOps.toList
  let t ← TreeK.flatten ⟨tops⟩
  let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let xs ← scan R get fs
  select cap (xs.mergeSort fun a b => pathStr a.1 ≤ pathStr b.1)

theorem paths_eq (cap : Nat) (R : Rd) (get : Path → FRC) :
    paths cap R get = (viewFilesRd R get).bind fun w => select cap (w.map measure) := by
  simp only [paths, viewFilesRd]
  cases TreeK.flatten ⟨(get treePath).treeOps.toList⟩ with
  | none => rfl
  | some t =>
    simp only [scan_eq, bind, Option.bind]
    have hm (w : WorkspaceB) : (mkWorkspaceB w).map measure =
        (w.map measure).mergeSort (fun a b => pathStr a.1 ≤ pathStr b.1) :=
      List.map_mergeSort (fun _ _ _ _ => rfl)
    generalize (List.mapM (fun x : Nat × List String => (fileLinesARd R (get (fileKey x.1))).map
      fun ls => (x.2, joinBA (ls.map Prod.snd))) ((liveFiles (get treePath).treeOps.toList t).filter
        fun x => !x.2.contains ".mochi")) = ws
    cases ws <;> simp [hm]

def cold (cap : Nat) (R : Rd) (n : Nat) : Option (List (List String)) :=
  paths cap R (if R.headIs == some n then R.head else readSnap R n)

theorem cold_eq (cap : Nat) (R : Rd) (n : Nat) :
    cold cap R n = (SavedBasis.basis none none R n).bind fun w =>
      if w.foldl (fun z (p,b) =>
        z + b.size + p.foldl (fun z s => z + s.utf8ByteSize + 32) 64) 0 > cap
      then none else some (w.map Prod.fst) := by
  unfold cold
  rw [paths_eq]
  simp only [SavedBasis.basis, basisTab, basisAt, basisRd, select, List.foldl_map,
    List.map_map, Function.comp_def, measure, charge]
  split <;> rfl

#print axioms deps_eq
#print axioms frontier_cached
#print axioms frontier_eq
#print axioms check_eq
#print axioms admission_eq
#print axioms joinGo_size
#print axioms joinedSize_eq
#print axioms scan_eq
#print axioms paths_eq
#print axioms cold_eq

/-- An apparent duplicate can be this very submission after a lost reply.
A metadata hit defers to the full planner, including its tree guard. It
never certifies a retry or authorizes a write. -/
def retryHeader (c : Cells) (R : Rd) (ag it : String) (b : Base) (i : Nat) : Bool :=
  match c[i]? with
  | some x => x.payload.info.agent == ag && x.payload.info.intent == it && x.payload.deps == baseDeps b
  | none => match R.obj i with
    | some o => o.info.agent == ag && o.info.intent == it && o.deps == baseDeps b
    | none => false

def possibleRetry (c : Cells) (R : Rd) (ag it : String) (b : Base) : Bool :=
  R.main.toList.any (retryHeader c R ag it b)

theorem no_retry {R : Rd} {st : FState} (hR : R.Agrees st) (c : Cells)
    (hc : (cache c).Valid R) (ag it : String) (b : Base)
    (h : possibleRetry c R ag it b = false) (pre : ChangeId → Option FState) (files : WorkspaceB) :
    priorLandingWB st pre ag it b files = none ∧ priorLandingWBU st pre ag it b files = none := by
  have miss (i) (hi : i ∈ st.main.toList) (o : CObj) (ho : st.changes[i]? = some o) :
      (o.info.agent == ag && o.info.intent == it && o.deps == baseDeps b) = false := by
    have he : R.obj i = some o := (hR.obj i).trans ho
    have hn : retryHeader c R ag it b i = false := by
      apply Bool.eq_false_iff.mpr
      intro hx
      have ha : R.main.toList.any (retryHeader c R ag it b) = true :=
        List.any_eq_true.mpr ⟨i,by rw [hR.main]; exact hi,hx⟩
      exact Bool.false_ne_true (h.symm.trans ha)
    unfold retryHeader at hn
    cases hx : c[i]? with
    | none => simpa only [hx,he] using hn
    | some x =>
      have hm : (cache c).entries[i]? = some x.value.get := by
        simp only [cache,Std.HashMap.getElem?_map,hx,Option.map_some]
      obtain ⟨u,hu,hk⟩ := hc i _ hm
      rw [he] at hu
      cases hu
      rw [x.value_eq] at hk
      have hi' := congrArg ChangeKeys.info hk
      have hd := congrArg ChangeKeys.deps hk
      change o.info = x.payload.info at hi'
      change o.deps = x.payload.deps at hd
      simpa only [hx,hi',hd] using hn
  constructor <;> apply List.find?_eq_none.mpr <;> intro i hi <;>
    cases ho : st.changes[i]? with
    | none => simp
    | some o => simp [miss i hi o ho]

#print axioms no_retry

end Mochi.Foot.LandAdmission
