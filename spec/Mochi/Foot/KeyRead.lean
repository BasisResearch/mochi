import Mochi.Foot.PlanLazy
import Mochi.Disk.StoreRd
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- Prepare just the key's operation records for flattening. -/
def keyReads (R : Rd) (p : Path) : Rd :=
  let C := opsIndex ((R.writers p).flatMap fun c =>
    (R.obj c).toList.flatMap fun o => objOpsAt o p)
  { R with op := fun x => match C[x]? with | some co => some co | none => R.op x }

theorem keyReads_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (p : Path) :
    keyReads R p = R := by
  have H : ∀ co ∈ ((R.writers p).flatMap fun c =>
      (R.obj c).toList.flatMap fun o => objOpsAt o p), st.env.ops[co.id]? = some co := by
    intro co hc
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨o, ho, hc⟩ := List.mem_flatMap.1 hc
    have ho' : R.obj c = some o := by simpa using ho
    rw [hR.obj] at ho'
    exact objOpsAt_reg I ho' p co hc
  have he : (fun x => match (opsIndex ((R.writers p).flatMap fun c =>
      (R.obj c).toList.flatMap fun o => objOpsAt o p))[x]? with
        | some co => some co | none => R.op x) = R.op := by
    funext x
    cases hc : (opsIndex _)[x]? with
    | none => rfl
    | some co =>
      have hs := opsIndex_sub (fun x => st.env.ops[x]?) _ H x co hc
      exact hs.symm.trans (hR.op x).symm
  dsimp only [keyReads]
  rw [he]

def readViewKey (R : Rd) (i : ChangeId) : ReadView :=
  ⟨(readSnap R i treePath).treeOps.toList, fun f =>
    readLines (keyReads R (fileKey f)) (readSnap R i (fileKey f))⟩

theorem readViewKey_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (i : ChangeId) :
    readViewKey R i = readView R i := by
  simp only [readViewKey,readView,keyReads_eq I hR]

def readFilesKeyB (R : Rd) (i : ChangeId) : Option WorkspaceB :=
  let tops := (readSnap R i treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
    (fs.mapM fun (x : Nat × List String) =>
      (readLinesA (keyReads R (fileKey x.1)) (readSnap R i (fileKey x.1))).map fun ls =>
        (x.2, joinBA (ls.map (·.2)))).map mkWorkspaceB

theorem readFilesKeyB_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (i) :
    readFilesKeyB R i = readFilesB R i := by
  simp only [readFilesKeyB,readFilesB,keyReads_eq I hR]
  rfl

def statusKeyB (R : Rd) (json : Bool) (ws : String) (inp : InputB) : List Action :=
  match Base.parse inp.base.toList with
  | none => failA json s!"{ws} is not a workspace (no {baseFile (wsDir ws)})"
  | some (.head _) => failA json s!"{ws} is based on the head of an older mochi; make a new workspace"
  | some (.change n) =>
    if !readMainHas R n then failA json s!"change {n} has not landed" else
    match readFilesKeyB R n with
    | some W => statusReport json ws n
        (wsDiffB (mkWorkspaceB (inp.files.filter fun (p, _) => !p.contains ".mochi")) W) []
    | none => statusV json ws inp.toInput (readMainHas R) (readSides R) (readView R)

/-! K8i/M8c: the base view, read per file but holding bytes ONLY for the paths the
workspace touched. `wsDiffB mine base` inspects `base` only at `mine`'s paths
(for `changed`/`added`) and through its path list (for `removed`), never at other
paths' bytes -- so a base whose non-`mine` entries carry empty bytes gives the same
diff. On Kensa (1,625 files, 166 MB, large binaries) this drops the status planning
child from ~5.9 GB (every file's texts held) to the tree-record floor (~1.6 GB);
non-`mine` texts are read to keep `readLinesA`'s none-propagation exact, then dropped.
`readFilesKeyB` still names the whole view in the spec; `statusDiffKey_eq` proves this
is its diff. -/

/-- Keep a file's bytes only if its path is one the workspace touched; others
become empty. `.1` (the path) is preserved, which is what the sort and the diff
look at. -/
def wsMask (mp : List (List String)) (e : List String × ByteArray) : List String × ByteArray :=
  (e.1, if mp.contains e.1 then e.2 else ByteArray.empty)

def baseRowKept (R : Rd) (n : ChangeId) (mp : List (List String))
    (x : Nat × List String) : Option (List String × ByteArray) :=
  (readLinesA (keyReads R (fileKey x.1)) (readSnap R n (fileKey x.1))).map fun ls =>
    (x.2, if mp.contains x.2 then joinBA (ls.map (·.2)) else ByteArray.empty)

theorem baseRowKept_mask (R : Rd) (n : ChangeId) (mp : List (List String)) (x : Nat × List String) :
    baseRowKept R n mp x =
      ((readLinesA (keyReads R (fileKey x.1)) (readSnap R n (fileKey x.1))).map
        fun ls => (x.2, joinBA (ls.map (·.2)))).map (wsMask mp) := by
  unfold baseRowKept
  rw [Option.map_map]
  apply congrArg (fun f => Option.map f _)
  funext ls
  unfold wsMask
  rfl

/-- `List.mapM` through an `Option.map` on each element. -/
theorem mapM_omap {α β γ : Type} (f : α → Option β) (g : β → γ) : ∀ l : List α,
    l.mapM (fun x => (f x).map g) = (l.mapM f).map (List.map g)
  | [] => rfl
  | x :: l => by
    simp only [List.mapM_cons]
    cases f x with
    | none => rfl
    | some y => simp only [Option.map_some, mapM_omap f g l]
                cases l.mapM f <;> rfl

/-- `List.lookup` through a key-preserving value map. -/
theorem lookup_map_val (g : List String → ByteArray → ByteArray)
    (l : List (List String × ByteArray)) (p : List String) :
    (l.map fun e => (e.1, g e.1 e.2)).lookup p = (l.lookup p).map (g p) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.lookup_cons, List.lookup_cons]
    cases h : p == e.1 with
    | false => simp only [h]; exact ih
    | true => have hpe : p = e.1 := eq_of_beq h
              subst hpe; simp [h]

/-- The pathwise filter-then-map-fst equals map-fst-then-filter. -/
theorem filter_fst_map {α} (l : List (List String × α)) (Q : List String → Bool) :
    (l.filter fun e => Q e.1).map (·.1) = (l.map (·.1)).filter Q := by
  induction l with
  | nil => rfl
  | cons e l ih => by_cases h : Q e.1 <;> simp [List.filter_cons, h, ih]

/-- `wsDiffB` against a base whose non-workspace bytes are blanked is the diff
against the real base: it reads base only at `mine`'s paths and through its path
list. -/
theorem wsDiffB_mask (mine W : WorkspaceB) :
    wsDiffB mine (W.map (wsMask (mine.map (·.1)))) = wsDiffB mine W := by
  have hw : W.map (wsMask (mine.map (·.1)))
      = W.map (fun e => (e.1, (fun q b => if (mine.map (·.1)).contains q then b
        else ByteArray.empty) e.1 e.2)) := by
    apply List.map_congr_left; intro x _; rfl
  have hlook : ∀ e ∈ mine, (W.map (wsMask (mine.map (·.1)))).lookup e.1 = W.lookup e.1 := by
    intro e he
    have hc : (mine.map (·.1)).contains e.1 = true :=
      List.elem_eq_true_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hm := lookup_map_val
      (fun q b => if (mine.map (·.1)).contains q then b else ByteArray.empty) W e.1
    rw [hw, hm, hc]
    simp only [if_true]
    cases W.lookup e.1 <;> rfl
  have hpaths : (W.map (wsMask (mine.map (·.1)))).map (·.1) = W.map (·.1) := by
    rw [List.map_map]; apply List.map_congr_left; intro x _; rfl
  unfold wsDiffB
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (mine.filter _).map (·.1) = (mine.filter _).map (·.1)
    congr 1; apply List.filter_congr; intro e he; simp only [hlook e he]
  · show (mine.filter _).map (·.1) = (mine.filter _).map (·.1)
    congr 1; apply List.filter_congr; intro e he; simp only [hlook e he]
  · show (List.map (·.1) ((W.map (wsMask (mine.map (·.1)))).filter
        (fun e => (mine.lookup e.1).isNone)))
        = List.map (·.1) (W.filter (fun e => (mine.lookup e.1).isNone))
    rw [filter_fst_map (W.map (wsMask (mine.map (·.1)))) (fun p => (mine.lookup p).isNone),
        filter_fst_map W (fun p => (mine.lookup p).isNone), hpaths]

def statusDiffKey (R : Rd) (n : ChangeId) (mine : WorkspaceB) :
    Option (List (List String) × List (List String) × List (List String)) :=
  let tops := (readSnap R n treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
    (fs.mapM (baseRowKept R n (mine.map (·.1)))).map fun kept =>
      wsDiffB mine (mkWorkspaceB kept)

theorem statusDiffKey_eq (R : Rd) (n : ChangeId) (mine : WorkspaceB) :
    statusDiffKey R n mine = (readFilesKeyB R n).map (wsDiffB mine) := by
  have hb : baseRowKept R n (mine.map (·.1))
      = (fun x => ((readLinesA (keyReads R (fileKey x.1)) (readSnap R n (fileKey x.1))).map
          fun ls => (x.2, joinBA (ls.map (·.2)))).map (wsMask (mine.map (·.1)))) := by
    funext x; exact baseRowKept_mask R n (mine.map (·.1)) x
  cases hf : TreeK.flatten ⟨(readSnap R n treePath).treeOps.toList⟩ with
  | none => simp only [statusDiffKey, readFilesKeyB, hf]; rfl
  | some t =>
    simp only [statusDiffKey, readFilesKeyB, hf, hb]
    rw [mapM_omap _ (wsMask (mine.map (·.1))), Option.map_map, Option.map_map]
    congr 1
    funext full
    simp only [Function.comp]
    have hsort : mkWorkspaceB (List.map (wsMask (mine.map (·.1))) full)
        = (mkWorkspaceB full).map (wsMask (mine.map (·.1))) := by
      unfold mkWorkspaceB
      exact (List.map_mergeSort (f := wsMask (mine.map (·.1))) (fun _ _ _ _ => rfl)).symm
    rw [hsort, wsDiffB_mask]

/-- `statusKeyB` with the whole-store side data bound once, as `statusSides`
does for `statusB`. -/
def statusKeySides (R : Rd) (json : Bool) (ws : String) (inp : InputB) : List Action :=
  match Base.parse inp.base.toList with
  | none => failA json s!"{ws} is not a workspace (no {baseFile (wsDir ws)})"
  | some (.head _) => failA json s!"{ws} is based on the head of an older mochi; make a new workspace"
  | some (.change n) =>
    if !readMainHas R n then failA json s!"change {n} has not landed" else
    match readFilesKeyB R n with
    | some W => statusReport json ws n
        (wsDiffB (mkWorkspaceB (inp.files.filter fun (p, _) => !p.contains ".mochi")) W) []
    | none => statusV json ws inp.toInput (readMainHas R) (sidesFrom (sideData R) R) (readView R)

@[csimp] theorem statusKeyB_eq_sides : @statusKeyB = @statusKeySides := by
  funext R json ws inp
  simp only [statusKeyB, statusKeySides, sidesFrom_eq]

/-- `statusKeyB` with the whole-store side data bound once (`statusSides`) and the
clean-base diff streamed (`statusDiffKey`), so the planning child does not hold the
whole view. -/
def statusKeySidesMasked (R : Rd) (json : Bool) (ws : String) (inp : InputB) : List Action :=
  match Base.parse inp.base.toList with
  | none => failA json s!"{ws} is not a workspace (no {baseFile (wsDir ws)})"
  | some (.head _) => failA json s!"{ws} is based on the head of an older mochi; make a new workspace"
  | some (.change n) =>
    if !readMainHas R n then failA json s!"change {n} has not landed" else
    match statusDiffKey R n (mkWorkspaceB (inp.files.filter fun (p, _) => !p.contains ".mochi")) with
    | some d => statusReport json ws n d []
    | none => statusV json ws inp.toInput (readMainHas R) (sidesFrom (sideData R) R) (readView R)

theorem statusKeyB_eq_masked : @statusKeyB = @statusKeySidesMasked := by
  funext R json ws inp
  unfold statusKeyB statusKeySidesMasked
  rw [sidesFrom_eq]
  cases Base.parse inp.base.toList with
  | none => rfl
  | some b => cases b with
    | head _ => rfl
    | change n =>
      by_cases hm : readMainHas R n = true
      · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [statusDiffKey_eq]
        cases readFilesKeyB R n <;> rfl
      · simp only [hm]; rfl

/-- Preserve the original side-bound interface while compiling it to the proved
streaming implementation. -/
@[csimp] theorem statusKeySides_eq_masked : @statusKeySides = @statusKeySidesMasked :=
  statusKeyB_eq_sides.symm.trans statusKeyB_eq_masked

#print axioms statusKeyB_eq_masked
#print axioms statusKeySides_eq_masked

theorem statusKeyB_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (j ws inp) :
    statusKeyB R j ws inp = statusB R j ws inp := by
  simp only [statusKeyB,statusB,readFilesKeyB_eq I hR]
  rfl

#print axioms keyReads_eq
end Mochi.Foot
namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot
def planWsKey (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (S : SnapF) : Plan :=
  match req with
  | .agent (.wsRm n j) inp => actionsPlan (runAOnRest (.wsRm n j)
      { inp.toInput with now := now } (Thunk.pure []) (Thunk.pure []) default)
  | .agent (.wsView n j) inp =>
      -- C31-G7-head-view, as in `planWsLazy`, through the key-cached view.
      match readFrontier R with
      | [f] => actionsPlan (
          if !validWsName n then failA j s!"invalid workspace name {n}" else
          if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
          checkoutVMark now j n (readSides R) (readViewKey R f) (wsDir n) (viewMarker [f]))
      | _ =>
          if R.hasObj (MergedReader.hash R (readFrontier R) n) then
            reloadPlan prov rows now req ⟨S.bytes,S.l,.ok default⟩
          else actionsPlan (
            if !validWsName n then failA j s!"invalid workspace name {n}" else
            if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
            readMergedCheckout now j n R)
  | .agent (.wsNew n (some i) j) inp => actionsPlan (
      if !validWsName n then failA j s!"invalid workspace name {n}" else
      if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
      if readMainHas R i then checkoutV now j n (readSides R) (readViewKey R i) (wsDir n) (.change i)
      else failA j s!"change {i} has not landed")
  | .agent (.wsNew n none j) inp =>
      match readFrontier R with
      | [f] => actionsPlan (
          if !validWsName n then failA j s!"invalid workspace name {n}" else
          if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
          checkoutV now j n (readSides R) (readViewKey R f) (wsDir n) (.change f))
      | _ => reloadPlan prov rows now req ⟨S.bytes,S.l,.ok default⟩
  | _ => reloadPlan prov rows now req ⟨S.bytes,S.l,.ok default⟩


theorem planWsKey_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (prov rows now req S) :
    planWsKey prov rows now R req S = planWsLazy prov rows now R req S := by
  simp only [planWsKey,planWsLazy,readViewKey_eq I hR]
  rfl

def planWsCached (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd with
  | .ok D =>
    if isWs req then planWsKey prov rows now D.reads req S
    else planRd prov rows now req S
  | .error _ => planRd prov rows now req S

theorem planWsCached_sound (prov rows now req S S') (h : RelF2 S S') (I : InvSnap S') :
    planWsCached prov rows now req S = mkOfGT prov rows none none now req S' := by
  have hp := planRd_sound prov rows now req S S' h I
  suffices planWsCached prov rows now req S = planRd prov rows now req S by exact this.trans hp
  have hst := h.2.2.2.1
  unfold StoreReadsFor at hst
  unfold planWsCached
  cases hr : S.rd with
  | error e => rfl
  | ok D =>
    cases hs : S'.st with
    | error e => rw [hr,hs] at hst; exact hst.elim
    | ok st =>
      rw [hr,hs] at hst
      dsimp only
      split
      · next hw =>
        rw [planWsKey_eq (I st hs) hst.reads,planRd_eq_lazy]
        simp only [planRdLazy,hr,hw,ite_true]
      · rfl

def planKey (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd, req with
  | .ok D, .agent (.status ws j) inp => actionsPlan (statusKeyB D.reads j ws inp)
  | _, _ => planWsCached prov rows now req S

theorem planKey_sound (prov rows now req S S') (h : RelF2 S S') (I : InvSnap S') :
    planKey prov rows now req S = mkOfGT prov rows none none now req S' := by
  have hp := planWsCached_sound prov rows now req S S' h I
  have hst := h.2.2.2.1
  unfold StoreReadsFor at hst
  cases hr : S.rd with
  | error e => simpa only [planKey,hr] using hp
  | ok D =>
    cases hs : S'.st with
    | error e => rw [hr,hs] at hst; exact hst.elim
    | ok st =>
      rw [hr,hs] at hst
      cases req with
      | other q => simpa only [planKey,hr] using hp
      | agent cmd inp =>
        cases cmd <;> try { simpa only [planKey,hr] using hp }
        case status ws j =>
          rw [show planKey prov rows now (.agent (.status ws j) inp) S =
            planRd prov rows now (.agent (.status ws j) inp) S by
              simp only [planKey,hr,statusKeyB_eq (I st hs) hst.reads,planRd,
                Foot.planRd,isLand,isRefreshResolve,isWs,isAgentRead,planReadF]
              rfl]
          exact planRd_sound prov rows now _ S S' h I

def opsKey (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (objects : Thunk ByteArray) (log : ByteArray) (D : StoreRd) : FOps :=
  { opsRd prov rows objects log D with plan := planKey prov rows }

theorem opsKey_sound (prov rows) {objects : Thunk ByteArray} {log : ByteArray}
    {D : StoreRd} {st : FState} (hl : FState.loadB objects.get log = .ok st)
    (hD : D.Agrees st) :
    FOk2 (opsKey prov rows objects log D) (mkOfGT prov rows none none) := by
  exact ⟨StoreRd.bootPinned_sound hl hD,
    fun R st ob lb b hl I hR => StoreRd.after_sound hl I hR b.objs b.recs,
    planKey_sound prov rows⟩

#print axioms planKey_sound
#print axioms opsKey_sound
end Mochi.Remote.RdMachine
