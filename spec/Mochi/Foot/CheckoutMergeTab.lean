import Mochi.Foot.TreeHeadMemo
import Mochi.Foot.CheckoutMerge
import Mochi.Foot.PreparedAdvance

/-! Extend the existing flat prefix across the empty merge object, so a
multi-head checkout reuses its file rows as well as its mapped history. -/
set_option maxHeartbeats 2000000

namespace Mochi.Foot.CheckoutMergeTab
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def mergeObject (cache : KeyCache) (R : Rd) (n : String) : CObj :=
  ⟨R.nextChange,cachedFrontier cache R,[],⟨n,"merge heads"⟩,[],[]⟩

theorem mergeObject_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (n : String) :
    mergeObject cache R n = PreviewRd.mergeObj R n "merge heads" := by
  simp only [mergeObject,PreviewRd.mergeObj,cachedFrontier_eq cache R hc]
  rfl

def multi (tab : Option TabI) (cache : KeyCache) (now : Nat) (R : Rd) (n : String) (json : Bool) : List Action :=
  let R := TreeHeadMemo.reader cache R
  let o := mergeObject cache R n
  let A := PreviewRd.result R o
  let advanced := PreparedAdvance.afterFast tab (cache.add o) R A
  let Q := LandTextCache.reader advanced A
  mergeThen json (PreviewRd.landActions o none) (CheckoutTree.actions (cache.add o) none advanced now json n Q o.id)

theorem multi_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R) (now : Nat) (n : String) (json : Bool)
    (hh : R.hasObj (objHash (cobjC.enc (PreviewRd.mergeObj R n "merge heads"))) = false) :
    multi tab cache now R n json = CheckoutMerge.multi cache now R n json := by
  obtain ⟨u,he,hA,Iu,Cu,ob2,lb2,hu⟩ := PreviewRd.merge_exists hl I hR n "merge heads" hh
  have ht' := UFlatRetry.advance_ok tab I hR ht cache hc _ he Iu hA hu
  have hk := flatPrefix_extend (UFlatRetry.kept_ok tab ht) (UFlatRetry.kept_main tab hR) I Iu he
  have ha := PreparedAdvance.afterFast_eq hu Iu hA (cache.add _) (cache.add_result_valid R hc _) tab R hk
  unfold multi CheckoutMerge.multi
  simp only [LandTextCache.reader_eq,TreeHeadMemo.reader_eq hl I hR cache hc,mergeObject_eq cache R hc]
  simp only [ha,PreparedAdvance.after_eq,LandTreeMemo.reader_eq (cache.add _) hu Iu hA (cache.add_result_valid R hc _)]
  rw [CheckoutNumbered.query_eq hu Iu hA (cache.add _) (cache.add_result_valid R hc _)]
  rw [CheckoutNumbered.checkout_eq none _ Iu hA ht' (fun c rows h => nomatch h),
    CheckoutNumbered.checkout_eq none none Iu hA (fun t h => nomatch h) (fun c rows h => nomatch h)]

def route (tab : Option TabI) (cache : KeyCache) (now : Nat) (R : Rd) (cmd : ACmd)
    (inp : InputB) : Option (List Action) :=
  match cmd with
  | .wsNew n none json =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      if (cachedFrontier cache R).length = 1 then none else
        if R.hasObj (objHash (cobjC.enc (mergeObject cache R n))) then none
        else some (multi tab cache now R n json)
    else none
  | _ => none

theorem route_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R) (now cmd inp) :
    route tab cache now R cmd inp = CheckoutMerge.route cache now R cmd inp := by
  cases cmd <;> try (solve | simp only [route,CheckoutMerge.route,cachedFrontier_eq cache R hc,mergeObject_eq cache R hc])
  case wsNew n base json =>
    cases base with
    | some i => rfl
    | none =>
      simp only [route,CheckoutMerge.route,cachedFrontier_eq cache R hc,mergeObject_eq cache R hc]
      by_cases hg : (validWsName n && inp.files.isEmpty && inp.base.isEmpty) = true
      · simp only [hg,ite_true]
        by_cases hf : (readFrontier R).length = 1
        · simp only [hf,ite_true]
        · simp only [hf,ite_false]
          cases hh : R.hasObj (objHash (cobjC.enc (PreviewRd.mergeObj R n "merge heads"))) with
          | true => simp only [hh,ite_true]
          | false => simp only [hh,Bool.false_eq_true,ite_false,multi_eq tab hl I hR ht cache hc now n json hh]
      · simp only [hg,Bool.false_eq_true,ite_false]

#print axioms mergeObject_eq
#print axioms multi_eq
#print axioms route_eq
end Mochi.Foot.CheckoutMergeTab
