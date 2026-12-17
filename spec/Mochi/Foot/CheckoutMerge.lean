import Mochi.Foot.ResolveEveryday
import Mochi.Foot.RefreshMerge

/-! Multi-head checkout extends the mapped reader by the exact old merge
object, rather than loading the complete object file after that merge. -/
set_option maxHeartbeats 2000000

namespace Mochi.Foot.CheckoutMerge
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def multi (cache : KeyCache) (now : Nat) (R : Rd) (n : String) (json : Bool) : List Action :=
  let o := PreviewRd.mergeObj R n "merge heads"
  let A := PreviewRd.result R o
  let Q := LandTextCache.reader none (LandTreeMemo.reader (cache.add o) A)
  mergeThen json (PreviewRd.landActions o none) (CheckoutNumbered.checkout none none now json n Q o.id)

theorem multi_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (inp : Input) (n : String) (json : Bool)
    (hf : ∀ f, st.frontier ≠ [f])
    (hh : R.hasObj (objHash (cobjC.enc (PreviewRd.mergeObj R n "merge heads"))) = false) :
    multi cache inp.now R n json = headWorkspaceOn inp json n ob.toList lb.toList st := by
  obtain ⟨u,hm,ha,hA,Iu,Cu,ob2,lb2,hu⟩ := PreviewRd.merge_ready hl I hR n "merge heads" hh
  unfold multi
  simp only [LandTextCache.reader_eq,LandTreeMemo.reader_eq (cache.add _) hu Iu hA (cache.add_result_valid R hc _)]
  rw [CheckoutNumbered.checkout_eq none none Iu hA (fun t h => nomatch h) (fun c rows h => nomatch h)]
  have he : ∀ fr, (∀ f, fr ≠ [f]) →
      (match fr with
       | [f] => checkoutActs inp.now json n st (st.changeView f) (wsDir n) (.change f)
       | _ =>
         let cid := st.nextChange
         let a1 := mergeHeadsOn st n "merge heads"
         if !snapAppends a1 then failA json (errText a1) else
         match afterOn st a1 with
         | some (.ok st1) => mergeThen json a1 (checkoutActs inp.now json n st1 (st1.changeView cid) (wsDir n) (.change cid))
         | some (.error e) => failA json e
         | none =>
           let d1 := (⟨ob.toList,lb.toList⟩ : Disk).performAll a1
           match FState.load d1.objs d1.log with
           | .error e => failA json e
           | .ok st1 => mergeThen json a1 (checkoutActs inp.now json n st1 (st1.changeView cid) (wsDir n) (.change cid))) =
      mergeThen json (PreviewRd.landActions (PreviewRd.mergeObj R n "merge heads") none)
        (checkoutActs inp.now json n u (u.changeView R.nextChange) (wsDir n) (.change R.nextChange)) := by
    intro fr hfr
    cases fr with
    | nil =>
      simp only [hm,show snapAppends (PreviewRd.landActions (PreviewRd.mergeObj R n "merge heads") none) = true from rfl,
        Bool.not_true,Bool.false_eq_true,ite_false,ha,hR.nextChange]
    | cons f tail =>
      cases tail with
      | nil => exact False.elim (hfr f rfl)
      | cons g rest =>
        simp only [hm,show snapAppends (PreviewRd.landActions (PreviewRd.mergeObj R n "merge heads") none) = true from rfl,
          Bool.not_true,Bool.false_eq_true,ite_false,ha,hR.nextChange]
  exact (he st.frontier hf).symm

def route (cache : KeyCache) (now : Nat) (R : Rd) (cmd : ACmd) (inp : InputB) : Option (List Action) :=
  match cmd with
  | .wsNew n none json =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      if (readFrontier R).length = 1 then none else
        if R.hasObj (objHash (cobjC.enc (PreviewRd.mergeObj R n "merge heads"))) then none
        else some (multi cache now R n json)
    else none
  | _ => none

theorem route_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (prov rows now cmd inp acts)
    (h : route cache now R cmd inp = some acts) :
    actionsPlan acts = daemonPlan prov rows now (.agent cmd inp) ⟨ob,lb,.ok st⟩ := by
  unfold route at h
  split at h
  · next n json =>
    split at h
    · next hc0 =>
      split at h
      · cases h
      · next hfr =>
        split at h
        · cases h
        · next hh =>
          have hacts : multi cache now R n json = acts := Option.some.inj h
          rw [← hacts]
          have hf : ∀ f, st.frontier ≠ [f] := by
            intro f he
            apply hfr
            rw [readFrontier_eq hR,he]
            rfl
          have hhi := Bool.eq_false_iff.mpr hh
          simp only [Bool.and_eq_true] at hc0
          obtain ⟨⟨hv,hfiles⟩,hbase⟩ := hc0
          have hfi : inp.toInput.files.isEmpty = true := by
            have hn : inp.files = [] := by simpa using hfiles
            simp [InputB.toInput,hn]
          have hba : inp.toInput.base.isEmpty = true := by
            have hs : inp.base.size = 0 := by simpa [ByteArray.isEmpty] using hbase
            have hn : (bl inp.base).length = 0 := by simpa only [bl,Array.length_toList,ByteArray.size] using hs
            simp [InputB.toInput,List.eq_nil_of_length_eq_zero hn]
          rw [daemon_rest prov rows now (.wsNew n none json) inp ob lb st (Or.inr rfl)]
          simp only [restActions,hv,hfi,hba,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false]
          exact congrArg actionsPlan (multi_eq hl I hR cache hc {inp.toInput with now} n json hf hhi)
    · cases h
  · cases h

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent cmd inp =>
    match route cache now D.reads cmd inp with
    | some acts => actionsPlan acts
    | none => ResolveEveryday.plan tab cache prov rows now req S
  | _,_ => ResolveEveryday.plan tab cache prov rows now req S

theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = ResolveEveryday.plan tab cache prov rows now req S := by
  cases hr : S.rd with
  | error e => cases req <;> simp only [plan,hr]
  | ok D =>
    cases req with
    | other q => simp only [plan,hr]
    | agent cmd inp =>
      simp only [plan,hr]
      cases ha : route cache now D.reads cmd inp with
      | none => rfl
      | some acts =>
        have hd := h.2.2.2.1
        cases hs : T.st with
        | error e => rw [hr,hs] at hd; exact hd.elim
        | ok st =>
          rw [hr,hs] at hd
          rw [ResolveEveryday.plan_sound tab cache prov rows now _ S T h I hc ht]
          cases cmd <;> try (simp only [route] at ha; cases ha)
          case wsNew n base json =>
            cases base with
            | some i => simp only [route] at ha; cases ha
            | none =>
              rw [RdMachine.mkOfGTU_nonland prov rows now _ T rfl,mkOfGT_eq]
              simp only [RepairGate.guardB,TreeGate.checkedReqB,RepairGate.guard,TextGate.checked,
                Bool.false_eq_true,ite_false]
              change actionsPlan acts = daemonPlan prov rows now (.agent (.wsNew n none json) inp) ⟨T.bytes,T.l,T.st⟩
              rw [hs]
              exact route_eq (h.2.2.2.2 st hs) (I st hs) hd.reads cache (hc D hr) prov rows now _ inp acts ha

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [plan_eq tab cache prov rows now req S T h I hc ht]
  exact ResolveEveryday.plan_sound tab cache prov rows now req S T h I hc ht

#print axioms multi_eq
#print axioms route_eq
#print axioms plan_eq
#print axioms plan_sound
end Mochi.Foot.CheckoutMerge
