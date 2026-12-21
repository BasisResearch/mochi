import Mochi.Foot.PatchFlatLand
import Mochi.Foot.FlatParent

set_option autoImplicit false
namespace Mochi.Foot.UFlatRetry
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def view (tab : Option TabI) (R : Rd) (on : Option ChangeId) : WorkspaceB :=
  let tops := (baseGetRd R on treePath).treeOps.toList
  let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
  mkWorkspaceB (fs.map fun (x : Tree.Inode × List String) =>
    match fileLinesTab tab R on x.1 with
    | some ls => (x.2, joinBA (ls.map (·.2)))
    | none => (x.2, (((ReplyRd.sidesW R x.1).head?.map (·.2)).getD []).toByteArray))

theorem view_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (on : Option ChangeId) :
    view tab R on = RefreshRd.viewFilesAnyB R on := by
  simp only [view,RefreshRd.viewFilesAnyB,RefreshRd.filesAnyB,fileLinesTab_eq tab I hR ht] <;> rfl

def go (tab : Option TabI) (get : Nat → Option ChangeKeys) (R : Rd)
    (ag it : String) (b : Base) (W : WorkspaceB) : List ChangeId → Option (Option ChangeId)
  | [] => some none
  | i :: ids =>
    match get i with
    | none => go tab get R ag it b W ids
    | some m =>
      if m.info.agent == ag && m.info.intent == it && m.deps == baseDeps b then
        let F := view tab R (some i)
        if eqWB F W then some (some i)
        else if p4ShapeB F W then none
        else go tab get R ag it b W ids
      else go tab get R ag it b W ids

theorem go_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (get : Nat → Option ChangeKeys) (ag it : String) (b : Base) (W : WorkspaceB)
    (ids : List ChangeId) :
    go tab get R ag it b W ids = UntouchedRd.retryGo get R ag it b W ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [go,UntouchedRd.retryGo,view_eq tab I hR ht,ih] <;> rfl

def retry (tab : Option TabI) (cache : KeyCache) (R : Rd) (ag it : String) (b : Base)
    (files : WorkspaceB) : Option (Option ChangeId) :=
  go tab (readKeysCache R.obj cache) R ag it b (mkWorkspaceB files) R.main.toList

theorem retry_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (cache : KeyCache) (ag it : String) (b : Base) (files : WorkspaceB) :
    retry tab cache R ag it b files = UntouchedRd.retry cache R ag it b files := by
  simp only [retry,UntouchedRd.retry,go_eq tab I hR ht]

def kept (tab : Option TabI) (R : Rd) : Option TabI :=
  match tab with
  | none => none
  | some t => if R.main.contains t.c then some t else none

theorem kept_ok (tab : Option TabI) {R : Rd} {st : FState}
    (ht : TabIFor st tab) : TabIFor st (kept tab R) := by
  cases tab with
  | none => intro t h; cases h
  | some t =>
    simp only [kept]
    split
    · intro u h; cases h; exact ht t rfl
    · intro u h; cases h

theorem kept_main (tab : Option TabI) {R : Rd} {st : FState} (hR : R.Agrees st) :
    ∀ t, kept tab R = some t → t.c ∈ st.main.toList := by
  cases tab with
  | none => intro t h; cases h
  | some t =>
    simp only [kept]
    split
    · next hm =>
      intro u h; cases h
      simpa [hR.main] using hm
    · intro u h; cases h

def advance (tab : Option TabI) (cache : KeyCache) (R : Rd) (o : CObj) : Option TabI :=
  advanceFlatParent (cache.add o) (PreviewRd.result R o) (kept tab R)

theorem advance_ok (tab : Option TabI) {R : Rd} {st u : FState} {ob2 lb2 : ByteArray}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (cache : KeyCache) (hc : cache.Valid R) (o : CObj)
    (he : st.extend [cobjC.enc o]
      ([Record.submit (objHash (cobjC.enc o)),Record.land o.id].map (Record.codec Codec.bytes).enc) = .ok u)
    (Iu : u.Inv) (hA : (PreviewRd.result R o).Agrees u)
    (hlu : FState.loadB ob2 lb2 = .ok u) : TabIFor u (advance tab cache R o) := by
  exact advanceFlatParent_ok hlu Iu hA (cache.add o) (cache.add_result_valid R hc o)
    (kept tab R) (flatPrefix_extend (kept_ok tab ht) (kept_main tab hR) I Iu he)

def checked (tab : Option TabI) (cache : KeyCache) (R : Rd) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback) (h : ∀ R, NativeThin.ExtraThin (extra R)) : Option (List Action) :=
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := PatchFlatLand.snapshot tab R P (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := PreviewRd.result R o
  let added := cache.add o
  let stored := NativeThin.landCertified added A o inp json ws dir on pr.2 extra h
  let acts := stored.1
  if stored.2 then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if retry (advance tab cache R o) added A ag it b files == some (some o.id) then some acts else none
  else none


theorem checked_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String))
    (extra : PreviewRd.ReadCallback) (h : ∀ R, NativeThin.ExtraThin (extra R)) :
    checked tab cache R P inp json ws dir files pr b on ag it rd extra h =
      PatchFlatLand.checked tab cache R P inp json ws dir files pr b on ag it rd extra h := by
  unfold checked PatchFlatLand.checked
  split
  · rfl
  · split
    · rfl
    · next hm =>
      have hm' : ∀ i, on = some i → R.main.contains i = true := by
        intro i hi
        cases on with
        | none => cases hi
        | some j => cases hi; simpa using hm
      dsimp only
      split
      · rfl
      · next hh =>
        let obj := PatchFlatLand.snapshot tab R P (mkWorkspaceB pr.1) on ag it rd
        have ho : obj = UntouchedRd.snapshot R P (mkWorkspaceB pr.1) on ag it rd :=
          PatchFlatLand.snapshot_plain_eq tab I hR ht P (mkWorkspaceB pr.1) on ag it rd
        have hh' : R.hasObj (objHash (cobjC.enc obj)) = false := Bool.eq_false_iff.2 hh
        have hh'' : R.hasObj (objHash (cobjC.enc
            (UntouchedRd.snapshot R P (mkWorkspaceB pr.1) on ag it rd))) = false := by
          rw [← ho]; exact hh'
        obtain ⟨u,he,hA,Iu,Cu,ob2,lb2,hlu⟩ :=
          UntouchedRd.result_ok hl I hR P (mkWorkspaceB pr.1) on ag it rd hm' hh''
        rw [← ho] at he hA
        have ht' := advance_ok tab I hR ht cache hc obj he Iu hA hlu
        rw [retry_eq (advance tab cache R obj) Iu hA ht']

def acts (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) :
    Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    if RetryRd.findKeys cache R (ag.getD (wsId ws)) it b files == some none &&
        UntouchedRd.retry cache R (ag.getD (wsId ws)) it b files == some none then
      if !(baseOnRd R b).2 then
        some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
      else
        let on := (baseOnRd R b).1
        let rd := rd ++ parseReads inp.reads
        let gr := buildReadsRd R inp files on rd
        let fs := fieldStatusRd R on files
        let pr := p4OnRd R files on
        let us := Foot.undecidedTab tab R on []
        let la := PatchFlatLand.leftAloneIf tab R (mkWorkspaceB pr.1) on us
        if !(undecidedOf la us).isEmpty then some (failA json (undecidedMsg (undecidedOf la us))) else
        checked tab cache R (UntouchedRd.patch R la) inp json (wsId ws) dir files pr b on (ag.getD (wsId ws)) it (rd ++ gr)
          (NativeLand.callback inp files json gr fs.1 fs.2.1 fs.2.2)
          (NativeThin.callback_thin inp files json gr fs.1 fs.2.1 fs.2.2)
    else none


theorem acts_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (json : Bool) :
    acts tab cache R inp files ws ag it rd json =
      PatchFlatLand.acts tab cache R inp files ws ag it rd json := by
  simp only [acts,PatchFlatLand.acts,checked_eq tab hl I hR ht cache hc] <;> rfl

def tryLand (tab : Option TabI) (cache : KeyCache) (R : Rd) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    Option (List Action) := acts tab cache R {inp.meta with now} inp.files ws ag it rd json


theorem tryLand_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (json : Bool) (inp : InputB) :
    tryLand tab cache R now ws ag it rd json inp =
      PatchFlatLand.tryLand tab cache R now ws ag it rd json inp := by
  simp only [tryLand,PatchFlatLand.tryLand,acts_eq tab hl I hR ht cache hc] <;> rfl

@[noinline] def nativePlan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.land ws ag it rd j) inp =>
    if prov && cachedGate cache D.reads then
      match tryLand tab cache D.reads now ws ag it rd j inp with
      | some acts =>
        let p := actionsPlan acts
        if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
        else RdMachine.compatibilityPlanU prov rows now req S
      | none => RdMachine.compatibilityPlanU prov rows now req S
    else RdMachine.compatibilityPlanU prov rows now req S
  | _,_ => RdMachine.compatibilityPlanU prov rows now req S


theorem nativePlan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    nativePlan tab cache prov rows now req S =
      PatchFlatLand.nativePlan tab cache prov rows now req S := by
  cases hr : S.rd with
  | error e => simp only [nativePlan,PatchFlatLand.nativePlan,hr]
  | ok D =>
    have hd := h.2.2.2.1
    cases hs : T.st with
    | error e => rw [hr,hs] at hd; exact hd.elim
    | ok st =>
      rw [hr,hs] at hd
      have hl := h.2.2.2.2 st hs
      cases req with
      | other r => simp only [nativePlan,PatchFlatLand.nativePlan,hr]
      | agent cmd inp =>
        cases cmd <;> simp only [nativePlan,PatchFlatLand.nativePlan,hr,
          tryLand_eq tab hl (I st hs) hd.reads (ht st hs) cache (hc D hr)] <;> rfl

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.land ..) _ =>
    let U := RdMachine.keyLandSnapshot cache S
    let V : RdMachine.SnapF := {U with rd := U.rd.map requestStore}
    nativePlan tab cache prov rows now req V
  | _ => RdMachine.planBoundedReads tab cache prov rows now req S


theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S =
      PatchFlatLand.plan tab cache prov rows now req S := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    case land ws ag it rd j =>
      simp only [plan,PatchFlatLand.plan]
      rw [RdMachine.keyLandSnapshot_eq cache S T h I hc,
        RdMachine.memoSnapshotFor_eq S T h I]
      exact nativePlan_eq tab cache prov rows now (.agent (.land ws ag it rd j) inp) S T h I hc ht

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [plan_eq tab cache prov rows now req S T h I hc ht]
  exact PatchFlatLand.plan_sound tab cache prov rows now req S T h I hc ht

#print axioms view_eq
#print axioms go_eq
#print axioms retry_eq
#print axioms kept_ok
#print axioms kept_main
#print axioms advance_ok
#print axioms checked_eq
#print axioms acts_eq
#print axioms tryLand_eq
#print axioms nativePlan_eq
#print axioms plan_eq
#print axioms plan_sound
end Mochi.Foot.UFlatRetry
