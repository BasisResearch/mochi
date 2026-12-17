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
