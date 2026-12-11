import Mochi.Forge.DiffDiskRun
import Mochi.Disk.DepsTab
import Mochi.Disk.IxSearch
import Mochi.Disk.ObjB
import Mochi.Disk.Reads

/-!
# C16-R-disk S1: the reads, from mapped tables

`mochi forge diffs-disk` reads the store's bytes once (`prep`): the change
index, each key's writers, each change's dependencies, the owner rows and the
two order checks. It writes the index and the dependency tables to files, maps
them, and drops the bytes. Each page then reads only the mapped files
(`diskV`).

**`diskOK`**: when the mapped files hold what `prep` wrote (`Mmap.model`) and
the checks passed, the reads are the loaded store's (`DiskOK`), so
`diffsD_eq` applies: the command prints the site's diffs (`diffsM_eq`).
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo Mochi.Disk
open Mochi.Forge.Thin (storeOfT expandT)

/-- What one read of the store's bytes gives. -/
structure Prep where
  ix : List (ChangeId × Nat × Nat)
  W : Std.HashMap Path (List ChangeId)
  deps : List (ChangeId × List ChangeId)
  own : OwnS
  main : List ChangeId

def prep (ob lb : ByteArray) : Prep :=
  let ix := ixL ob lb
  ⟨ix, writersD ob ix, depsList ob ix, (orderD ix).foldl (ownStep (changeAt ob ix)) ⟨true, none, #[]⟩, mainD lb⟩

/-! ### The one read, decoding without lists

`objAt` decodes through a `List UInt8` (about 24 bytes of memory per byte of
object: a 30 MB import is most of a gigabyte). The `B` versions decode the
slice in place (`decodeB_eq`), and are the same reads (`prepB_eq`). -/

def objAtB (ob : ByteArray) (j n : Nat) : Option CObj := decodeB cobjB (ob.extract j (j + n))

theorem objAtB_eq : objAtB = objAt := by
  funext ob j n; unfold objAtB objAt; exact decodeB_eq cobjB _

def changeAtB (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) (i : ChangeId) : Option CObj :=
  (ix.find? (·.1 == i)).bind fun x => objAtB ob x.2.1 x.2.2

theorem changeAtB_eq : changeAtB = changeAt := by
  funext ob ix i; unfold changeAtB changeAt; rw [objAtB_eq]

def ixWithB (ob : ByteArray) (L : List (Cli.Hash × Nat × Nat)) (rs : List (Record Cli.Hash)) :
    List (ChangeId × Nat × Nat) :=
  rs.filterMap fun r => match r with
    | .submit h => (L.find? (·.1 == h)).bind fun x =>
        (objAtB ob x.2.1 x.2.2).map fun o => (o.id, x.2.1, x.2.2)
    | .land _ => none

/-- The frames are hashed once (`objLocs` is an argument, not inside the loop). -/
def ixLB (ob lb : ByteArray) : List (ChangeId × Nat × Nat) :=
  ixWithB ob (objLocs ob) ((readRecords Codec.bytes lb.toList).1.getD [])

theorem ixLB_eq : ixLB = ixL := by
  funext ob lb; unfold ixLB ixWithB ixL ixOf ixWith; rw [objAtB_eq]; rfl

def writersStepB (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) (i : ChangeId)
    (m : Std.HashMap Path (List ChangeId)) : Std.HashMap Path (List ChangeId) :=
  match changeAtB ob ix i with
    | some o => ((Mochi.Forge.Thin.expandT o).writes.eraseDups).foldl (fun m p => m.insert p (i :: m.getD p [])) m
    | none => m

def writersB (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) : Std.HashMap Path (List ChangeId) :=
  (orderD ix).foldr (writersStepB ob ix) {}

theorem writersB_eq : writersB = writersD := by
  funext ob ix; unfold writersB writersD writersStepB writersStepD; rw [changeAtB_eq]; rfl

def depsListB (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) : List (ChangeId × List ChangeId) :=
  ix.filterMap fun e => (objAtB ob e.2.1 e.2.2).map fun o => (e.1, o.deps)

theorem depsListB_eq : depsListB = depsList := by
  funext ob ix; unfold depsListB depsList; rw [objAtB_eq]

/-- `prep`, decoding without lists. -/
def prepB (ob lb : ByteArray) : Prep :=
  let ix := ixLB ob lb
  ⟨ix, writersB ob ix, depsListB ob ix, (orderD ix).foldl (ownStep (changeAtB ob ix)) ⟨true, none, #[]⟩, mainD lb⟩

theorem prepB_eq : prepB = prep := by
  funext ob lb; unfold prepB prep; rw [ixLB_eq, writersB_eq, depsListB_eq, changeAtB_eq]

def fitsB (cs : List Nat) : Bool := cs.all (· < 256 ^ 8)

theorem fits_of (cs : List Nat) (h : fitsB cs = true) : Fits cs := by
  intro c hc; unfold fitsB at h; simpa using List.all_eq_true.1 h c hc

/-- The page reads, from the maps and what `prep` kept. -/
def diskV (om xm dx ex : Mmap) (W : Std.HashMap Path (List ChangeId)) (own : Array (Nat × ChangeId)) : DiskV :=
  ⟨changeAtMS om xm, fun p => W.getD p [], fun a => pastOf (depsAtM dx ex) (orderM xm) a, own⟩

/-- The checks the command makes before printing. -/
def checksOK (P : Prep) (xm dx ex : Mmap) : Bool :=
  P.own.ok && chainB (fun u v => decide (u ≤ v)) (P.own.rows.toList.map (·.1)) &&
    ordGo (depsAtM dx ex) {} (orderM xm)

theorem diskOK {ob lb : ByteArray} {st : FState} (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    {om xm dx ex : Mmap} (ho : om.model = ob) (hx : xm.model = encIx (ixL ob lb))
    (hfx : Fits (ixCells (ixL ob lb))) (hnx : (ixCells (ixL ob lb)).length < 256 ^ 8)
    (hd : dx.model = encIx (spanRows 0 (depsList ob (ixL ob lb))))
    (he : ex.model = encTM tabMagic (flatDeps (depsList ob (ixL ob lb))))
    (hfd : Fits (ixCells (spanRows 0 (depsList ob (ixL ob lb)))))
    (hnd : (ixCells (spanRows 0 (depsList ob (ixL ob lb)))).length < 256 ^ 8)
    (hfe : Fits (flatDeps (depsList ob (ixL ob lb))))
    (hc : checksOK (prep ob lb) xm dx ex = true) :
    DiskOK st (diskV om xm dx ex (prep ob lb).W (prep ob lb).own.rows) := by
  unfold checksOK at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hok, hsrt⟩, hord⟩ := hc
  have hG : changeAt ob (ixL ob lb) = fun i => st.changes[i]? := funext (changeAt_eq hl)
  have hO : (orderD (ixL ob lb)).filterMap (changeAt ob (ixL ob lb)) = LogF.objsOf st := by
    rw [hG, storeOrder_eqD hl]; rfl
  have hk : ordOK st = true := by
    unfold ordOK
    rw [depsAtM_load hl hd he hfd hnd hfe, orderM_eq hx hfx hnx, storeOrder_eqD hl] at hord
    exact hord
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (changeAtMS_eq ho hx hfx hnx i).trans (changeAt_eq hl i)
  · intro p; show (writersD ob (ixL ob lb)).getD p [] = _; rw [writersD_eq hl]
  · intro a ha
    show (pastOf (depsAtM dx ex) (orderM xm) a).contains = _
    rw [pastM_load hl hx hfx hnx hd he hfd hnd hfe a]
    have hP := pastQ_eq I ha
    rw [hk] at hP
    unfold inPastQ pastQ at hP
    simpa using hP
  · show (prep ob lb).own.rows.toList = _
    unfold prep; simp only
    rw [ownPass_rows, hO]
  · exact sortedA_of_chain _ hsrt
  · rw [← hO]
    apply ownPass_ok
    unfold prep at hok; exact hok

/-- **The command's diffs are the site's.** -/
theorem diffsM_eq {ob lb : ByteArray} {st : FState} (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    {om xm dx ex : Mmap} (ho : om.model = ob) (hx : xm.model = encIx (ixL ob lb))
    (hfx : Fits (ixCells (ixL ob lb))) (hnx : (ixCells (ixL ob lb)).length < 256 ^ 8)
    (hd : dx.model = encIx (spanRows 0 (depsList ob (ixL ob lb))))
    (he : ex.model = encTM tabMagic (flatDeps (depsList ob (ixL ob lb))))
    (hfd : Fits (ixCells (spanRows 0 (depsList ob (ixL ob lb)))))
    (hnd : (ixCells (spanRows 0 (depsList ob (ixL ob lb)))).length < 256 ^ 8)
    (hfe : Fits (flatDeps (depsList ob (ixL ob lb))))
    (hc : checksOK (prep ob lb) xm dx ex = true)
    (fl : Option (List (ChangeId × List Flag))) (pm : Option (Std.HashMap Nat (List String)))
    (hpm : pm = (files (srcWith st (storeOfT st))).map pathMap) :
    diffsD (diskV om xm dx ex (prep ob lb).W (prep ob lb).own.rows) pm (orderM xm)
        (Std.HashSet.ofList (prep ob lb).main).contains =
      diffsOf (siteJTH (hunkRows 3) st fl) := by
  rw [orderM_eq hx hfx hnx, storeOrder_eqD hl]
  have hl' : FState.load ob.toList lb.toList = .ok st := by rw [← loadB_eq]; exact hl
  apply diffsD_eq hl' I _ (diskOK hl I ho hx hfx hnx hd he hfd hnd hfe hc) fl pm hpm
  intro i
  rw [LogF.contains_ofList_iff]
  show decide (i ∈ mainD lb) = _
  rw [main_eqD hl]; rfl

/-- The same through the page cache, as the command writes them. -/
theorem diffsMC_eq {ob lb : ByteArray} {st : FState} (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    {om xm dx ex : Mmap} (ho : om.model = ob) (hx : xm.model = encIx (ixL ob lb))
    (hfx : Fits (ixCells (ixL ob lb))) (hnx : (ixCells (ixL ob lb)).length < 256 ^ 8)
    (hd : dx.model = encIx (spanRows 0 (depsList ob (ixL ob lb))))
    (he : ex.model = encTM tabMagic (flatDeps (depsList ob (ixL ob lb))))
    (hfd : Fits (ixCells (spanRows 0 (depsList ob (ixL ob lb)))))
    (hnd : (ixCells (spanRows 0 (depsList ob (ixL ob lb)))).length < 256 ^ 8)
    (hfe : Fits (flatDeps (depsList ob (ixL ob lb))))
    (hc : checksOK (prep ob lb) xm dx ex = true)
    (fl : Option (List (ChangeId × List Flag))) (pm : Option (Std.HashMap Nat (List String)))
    (hpm : pm = (files (srcWith st (storeOfT st))).map pathMap) (cap capT capP : Nat) :
    diffsDC (diskV om xm dx ex (prep ob lb).W (prep ob lb).own.rows) pm cap capT capP (orderM xm)
        (Std.HashSet.ofList (prep ob lb).main).contains =
      diffsOf (siteJTH (hunkRows 3) st fl) := by
  rw [diffsDC_eq _ (diskOK hl I ho hx hfx hnx hd he hfd hnd hfe hc).sorted]
  exact diffsM_eq hl I ho hx hfx hnx hd he hfd hnd hfe hc fl pm hpm

end Mochi.Forge.Site
