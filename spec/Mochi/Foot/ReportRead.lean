import Mochi.Foot.LandRead
import Mochi.Foot.ReplyScan
import Mochi.Hot.StaleG

/-! Landing report through mapped reads. Equality is to the existing
hot report for any invariant state with the loader cache shape; it does
not require a reference-store witness. Fallback scans discard each compact
change after producing its metadata or witness. -/
namespace Mochi.Foot.ReportRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def ids (R : Rd) (i : ChangeId) (p : Path) : List Nat :=
  ((R.obj i).map fun o => (atKey o.edits p).map (·.id)).getD []

theorem treeIds_eq {R : Rd} {st : FState} (hR : R.Agrees st) (C : CacheShape st)
    (i : ChangeId) : ids R i [] = st.treeIds.getD i [] := by
  rw [Std.HashMap.getD_eq_getD_getElem?, C.treeIds]
  simp only [ids, hR.obj]
  rfl

theorem lineIds_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) (C : CacheShape st)
    (i : ChangeId) (k : String) (ks : List String) : ids R i (k :: ks) = st.lineIds i (k :: ks) := by
  unfold ids
  rw [hR.obj]
  cases ho : st.changes[i]? with
  | some o => exact (I.lineIds i o ho k ks).symm
  | none =>
    have hc := C.lineOps i
    rw [ho] at hc
    simp only [Option.map_none] at hc
    unfold FState.lineIds
    rw [Std.HashMap.getD_eq_getD_getElem?, hc]
    rfl

def base (R : Rd) (i : ChangeId) (p : Path) : List Nat :=
  sortIds (((R.anc i).getD {}).toList.flatMap fun c => ids R c p)

theorem base_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) (C : CacheShape st)
    (i : ChangeId) : base R i = st.base i := by
  have ha : (R.anc i).getD {} = st.env.anc.getD i {} := by
    rw [hR.anc, Std.HashMap.getD_eq_getD_getElem?]
  funext p
  unfold base FState.base
  rw [ha]
  cases p with
  | nil => simp only [treeIds_eq hR C]
  | cons k ks => simp only [lineIds_eq hR I C]

def expand (R : Rd) (o : CObj) : Change Mochi.Impl.R :=
  ⟨o.id, o.deps, expandEditsF (base R o.id) ∅ o.edits, o.reads, o.info⟩

theorem expand_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) (C : CacheShape st)
    (o : CObj) : expand R o = expandF st o := by
  simp only [expand, expandF, base_eq hR I C]

def change (R : Rd) (cid : ChangeId) : Option (Change Mochi.Impl.R) :=
  (R.obj cid).map (expand R)

theorem change_lookup {st : FState} (I : st.Inv) (cid : ChangeId) :
    changeOf st cid = st.changes[cid]?.map (expandF st) := by
  cases ho : st.changes[cid]? with
  | some o => exact changeOf_some I ho
  | none =>
    cases hc : changeOf st cid with
    | none => rfl
    | some c =>
      have hm := (I.ordMem cid).1 (changeOf_mem I hc).1
      rw [Std.HashMap.contains_eq_isSome_getElem?, ho] at hm
      cases hm

theorem change_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) (C : CacheShape st)
    (cid : ChangeId) : change R cid = changeOf st cid := by
  rw [change_lookup I]
  simp only [change, hR.obj]
  rw [show expand R = expandF st from funext (expand_eq hR I C)]

def clean (R : Rd) : Path → Bool
  | [] => (TreeK.flatten ⟨(R.head treePath).treeOps.toList⟩).isSome
  | p@(_ :: _) => (ReplyRd.flat R (R.head p).asLines).isSome

theorem clean_eq {R : Rd} {st : FState} (hR : R.Agrees st) : clean R = headClean st := by
  funext p
  cases p <;> simp only [clean, headClean, hR.head, ReplyRd.flat_eq hR]

def lin (R : Rd) : Array Bool :=
  (R.main.toList.foldl (fun (p : List ChangeId × Array Bool) i =>
    (i :: p.1.filter (fun h => !(depsRd R i).contains h),
     p.2.push (p.1.all fun h => (depsRd R i).contains h))) ([], #[])).2

theorem lin_eq {R : Rd} {st : FState} (hR : R.Agrees st) : lin R = linBits st := by
  simp only [lin, linBits, hR.main, depsRd_eq hR]

def index (R : Rd) : HotL :=
  let spos := (R.storeOrder.toList.zipIdx).foldl (fun m (i, k) => m.insert i k)
    ({} : Std.HashMap ChangeId Nat)
  let mpos := (R.main.toList.zipIdx).foldl (fun m (i, k) => m.insert i k)
    ({} : Std.HashMap ChangeId Nat)
  ⟨R.writers, fun i => spos.getD i 0, fun i => mpos.getD i 0, lin R⟩

theorem index_agrees {R : Rd} {st : FState} (hR : R.Agrees st) : (index R).Agree st := by
  exact ⟨hR.writers, fun i => by simp only [index, hR.storeOrder]; rfl,
    fun i => by simp only [index, hR.main]; rfl, lin_eq hR⟩

def staleF (R : Rd) (M : List ChangeId) (c : Change Mochi.Impl.R) : List (ChangeId × List Path) :=
  let es := ReplyRd.edges R
  ReplyRd.scan R fun d => if decide (d.id ∈ M) then
    if c.reads.filter (· ∈ d.writes) ≠ [] ∧ d.id ≠ c.id ∧ reachB es c.id d.id = false then
      some (d.id, c.reads.filter (· ∈ d.writes))
    else none
  else none

theorem staleF_eq (R : Rd) (M : List ChangeId) (c : Change Mochi.Impl.R) :
    staleF R M c = staleByF (ReplyRd.store R) M c := by
  simp only [staleF, ReplyRd.edges_eq, ReplyRd.scan_eq, staleByF, List.filterMap_filter]

def staleFCached (R : Rd) (M : List ChangeId) (c : Change Mochi.Impl.R) : List (ChangeId × List Path) :=
  let es := ReplyRd.edges R
  let q := sidePast (adjOf es) (R.storeOrder.size + 1) c.id
  let main := Std.HashSet.ofList M
  ReplyRd.scan R fun d => if main.contains d.id then
    if c.reads.filter (· ∈ d.writes) ≠ [] ∧ d.id ≠ c.id ∧ sideHas es q d.id = false then
      some (d.id, c.reads.filter (· ∈ d.writes))
    else none
  else none

theorem staleFCached_eq (R : Rd) (M : List ChangeId) (c : Change Mochi.Impl.R) :
    staleFCached R M c = staleF R M c := by
  have hm (i : Nat) : (Std.HashSet.ofList M).contains i = decide (i ∈ M) := by
    rw [Std.HashSet.contains_ofList]
    exact Bool.eq_iff_iff.2 (by simp)
  simp only [staleFCached, staleF, hm, sideHas_eq, reachA_eq]
/-- Not `@[csimp]`. `staleF` carried TWO compile-time replacements at once --
this one and `staleF_eq_early` -- so which body actually ran was whichever the
compiler's map kept, and the "reject ancestors early" one could not be read
off the source either way. There is one now: `staleF_eq_idEarly`. These two
stay as the proof chain it is built on, not as rival implementations. -/
theorem staleF_eq_cached : @staleF = @staleFCached := by
  funext R M c
  exact (staleFCached_eq R M c).symm

/-- Reject ancestors before constructing/scanning their writes. Most landed
changes were seen; their large edit lists cannot contribute a witness.

This is what `staleFIdEarly` below actually achieves. The rejection here sits
inside the function `ReplyRd.scan` applies, and `scan` expands every change in
the store before applying it, so the edit lists were built and thrown away
exactly as before. -/
def staleFEarly (R : Rd) (M : List ChangeId) (c : Change Mochi.Impl.R) : List (ChangeId × List Path) :=
  let es := ReplyRd.edges R
  let q := sidePast (adjOf es) (R.storeOrder.size + 1) c.id
  let main := Std.HashSet.ofList M
  ReplyRd.scan R fun d => if main.contains d.id then
    if d.id ≠ c.id ∧ sideHas es q d.id = false then
      let ps := c.reads.filter (· ∈ d.writes)
      if ps ≠ [] then some (d.id, ps) else none
    else none
  else none

theorem staleF_eq_early : @staleF = @staleFEarly := by
  funext R M c
  rw [← staleFCached_eq]
  unfold staleFCached staleFEarly
  apply congrArg (ReplyRd.scan R)
  funext d
  by_cases hm : (Std.HashSet.ofList M).contains d.id = true
  · simp only [hm, ite_true]
    by_cases hd : d.id = c.id <;>
      by_cases hq : sideHas (ReplyRd.edges R)
        (sidePast (adjOf (ReplyRd.edges R)) (R.storeOrder.size + 1) c.id) d.id = false <;>
      by_cases hp : c.reads.filter (· ∈ d.writes) = [] <;> simp [hd, hq, hp]
  · simp only [hm, Bool.false_eq_true, ite_false]

/-- The fallback with the ancestor test moved in front of the expansion, which
is what `staleFEarly`'s comment always claimed. The test reads only `d.id`, so
`ReplyRd.scanOn` can apply it to the stored object and skip `expandT`
entirely for a change it rejects -- and it rejects almost the whole store,
because a landing's base is usually near the head and everything before it is
an ancestor. The equality is unconditional: it needs no store invariant,
because the candidates are still every change in store order. -/
def staleFIdEarly (R : Rd) (M : List ChangeId) (c : Change Mochi.Impl.R) : List (ChangeId × List Path) :=
  let es := ReplyRd.edges R
  let q := sidePast (adjOf es) (R.storeOrder.size + 1) c.id
  let main := Std.HashSet.ofList M
  ReplyRd.scanOn R (fun i => main.contains i && !decide (i = c.id) && !sideHas es q i) fun d =>
    let ps := c.reads.filter (· ∈ d.writes)
    if ps ≠ [] then some (d.id, ps) else none

@[csimp] theorem staleF_eq_idEarly : @staleF = @staleFIdEarly := by
  funext R M c
  rw [staleF_eq_early]
  unfold staleFEarly staleFIdEarly
  rw [ReplyRd.scanOn_eq]
  apply congrArg (ReplyRd.scan R)
  funext d
  by_cases hm : (Std.HashSet.ofList M).contains d.id = true
  · by_cases hd : d.id = c.id <;>
      by_cases hq : sideHas (ReplyRd.edges R)
        (sidePast (adjOf (ReplyRd.edges R)) (R.storeOrder.size + 1) c.id) d.id = false <;>
      simp [hm, hd, hq]
  · simp only [Bool.not_eq_true] at hm
    simp [hm]

/-- `stale`'s fallback, narrowed, and the mirror of `staleIxH`: the candidates
are the read keys' writers rather than every change in the store. -/
def staleIx (R : Rd) (M : List ChangeId) (spos : ChangeId → Nat)
    (c : Change Mochi.Impl.R) : List (ChangeId × List Path) :=
  staleIxG (fun i => (R.obj i).map Mochi.Forge.Thin.expandT) R.writers
    (ReplyRd.depEdges R) (R.storeOrder.size + 1) M spos c

def stale (R : Rd) (c : Change Mochi.Impl.R) : List (ChangeId × List Path) :=
  let X := index R
  let M := R.main.toList.dropLast
  match c.deps with
  | [f] =>
    let k := X.mpos f
    if M[k]? = some f ∧ X.lin[k]? = some true then
      staleByH (fun i => (R.obj i).map Mochi.Forge.Thin.expandT) R.writers
        (fun i => if i = c.id then none else some (X.mpos i)) X.spos (k + 1) (Mochi.Forge.Thin.thin c)
    else staleIx R M X.spos (Mochi.Forge.Thin.thin c)
  | _ => staleIx R M X.spos (Mochi.Forge.Thin.thin c)

/-- The dep edges the two layers read are the same list. -/
theorem depEdges_agrees {R : Rd} {st : FState} (hR : R.Agrees st) :
    ReplyRd.depEdges R = depEdgesH st := by
  unfold ReplyRd.depEdges depEdgesH
  rw [hR.storeOrder]
  simp only [hR.obj]
  rfl

/-- **The narrowed fallback is the same on both layers**, from the reads alone:
no store invariant, because nothing here is compared to `staleBy` yet. That is
what keeps `stale_eq`'s statement as it was. -/
theorem staleIx_staleIxH {R : Rd} {st : FState} (hR : R.Agrees st)
    (c : Change Mochi.Impl.R) :
    staleIx R st.main.toList.dropLast (fun i => (HotIx.build st).spos.getD i 0) c
      = staleIxH st c := by
  unfold staleIx staleIxH
  rw [show (fun i => (R.obj i).map Mochi.Forge.Thin.expandT) = ixGet st from
        funext fun i => by simp only [hR.obj, ixGet],
      show R.writers = fun p => (HotIx.build st).ix.getD p [] from funext hR.writers,
      depEdges_agrees hR, hR.storeOrder]
  rfl

theorem stale_eq {R : Rd} {st : FState} (hR : R.Agrees st) (c : Change Mochi.Impl.R) :
    stale R c = staleH st (HotIx.build st) c := by
  have X := index_agrees hR
  have hget : (fun i => (R.obj i).map Mochi.Forge.Thin.expandT) = ixGet st := by
    funext i
    simp only [hR.obj, ixGet]
  have hw : R.writers = fun p => (HotIx.build st).ix.getD p [] := funext X.ix
  have hsp := funext X.spos
  unfold stale staleH
  dsimp only
  rw [hsp]
  simp only [hR.main, mainOf, X.mpos, X.lin, hw, hget,
    staleIx_staleIxH hR]
  rcases hd : c.deps with _ | ⟨f, _ | ⟨g, ds⟩⟩ <;> rfl

/-- **The baseline kept under a stable name** (POLICY-A; Kiran 2026-12-28,
conditional certify, approved 2026-12-29). `stale` is proved equal to it by
`stale_eq_stock` under `R.Agrees st` and `st.Inv`: the narrow reads `R.writers`,
and that index answers for the store only when the store is well formed, so the
equality is conditional by nature rather than by convenience. -/
def stale_stock (R : Rd) (c : Change Mochi.Impl.R) : List (ChangeId × List Path) :=
  let X := index R
  let M := R.main.toList.dropLast
  match c.deps with
  | [f] =>
    let k := X.mpos f
    if M[k]? = some f ∧ X.lin[k]? = some true then
      staleByH (fun i => (R.obj i).map Mochi.Forge.Thin.expandT) R.writers
        (fun i => if i = c.id then none else some (X.mpos i)) X.spos (k + 1) (Mochi.Forge.Thin.thin c)
    else staleF R M (Mochi.Forge.Thin.thin c)
  | _ => staleF R M (Mochi.Forge.Thin.thin c)

/-- The narrowed fallback is the scan's answer, for any store and any `main`. -/
theorem staleIx_eq {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (M : List ChangeId) (c : Change Mochi.Impl.R) :
    staleIx R M (index R).spos c = staleF R M c := by
  rw [staleF_eq]
  unfold staleIx
  refine staleIxG_eq ?_ ?_ ?_ ?_
  · intro i c'
    rw [hR.obj, ReplyRd.store_eq hR]
    exact ixGet_iff I
  · intro p i
    rw [hR.writers, ReplyRd.store_eq hR]
    exact writersIx_iff I
  · rw [ReplyRd.depEdges_eq, ReplyRd.edges_eq]
  · rw [ReplyRd.store_eq hR]
    exact (storePos_pairwise I).imp fun {a b} h => by
      rw [(index_agrees hR).spos a.id, (index_agrees hR).spos b.id]; exact h

theorem stale_eq_stock (R : Rd) (st : FState) (hR : R.Agrees st) (I : st.Inv)
    (c : Change Mochi.Impl.R) : stale R c = stale_stock R c := by
  unfold stale stale_stock
  rcases c.deps with _ | ⟨f, _ | ⟨g, l⟩⟩ <;>
    simp only [staleIx_eq I hR] <;> rfl

def report (R : Rd) (cid : ChangeId) : Except String (Change Mochi.Impl.R × Report) :=
  if R.main.toList.getLast? ≠ some cid then .error s!"change {cid} is not the last landing" else
  match change R cid with
  | none => .error s!"change {cid} is missing"
  | some c =>
    let sb := stale R c
    let cf := (keys c).filter fun p => !clean R p
    .ok (c, ⟨flagList (!sb.isEmpty) (!cf.isEmpty), sb, cf⟩)

theorem report_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) (C : CacheShape st)
    (cid : ChangeId) : report R cid = (hotRep st cid).map (fun (_, c, r) => (c, r)) := by
  have hm : R.main.toList = mainOf st := congrArg Array.toList hR.main
  have hc : change R = changeOf st := funext (change_eq hR I C)
  have hs : stale R = staleH st (HotIx.build st) := funext (stale_eq hR)
  unfold report hotRep reportDataOnH
  rw [hm, hc, hs, clean_eq hR]
  dsimp only
  split
  · rfl
  · cases changeOf st cid <;> rfl

end Mochi.Foot.ReportRd
