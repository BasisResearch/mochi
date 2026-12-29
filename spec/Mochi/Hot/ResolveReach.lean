import Mochi.Hot.ResolveH
import Mochi.Hot.Gate
import Mochi.Impl.Agent.ReachF

/-! Resolve's nonlinear report fallback: one past search, reused by every
candidate. Definitions and statements of the original report stay unchanged. -/
namespace Mochi.Impl.Agent.ResolveReach
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- Logical predicate. Runtime consumers hold `PastCache` data because Lean
can eta-expand a predicate-producing function into each call. -/
@[noinline] def pastPred (es : List (Nat × Nat)) (n a : Nat) : Nat → Bool :=
  let p := pastF (adjOf es) n a
  match p with
  | some s => fun b => s.contains b
  | none => fun b => reachB es a b

theorem pastPred_eq (es : List (Nat × Nat)) (n a : Nat) :
    pastPred es n a = reachB es a := by
  funext b
  rw [← reachA_eq (es := es) n a]
  unfold pastPred reachA
  cases pastF (adjOf es) n a <;> rfl

structure PastCache where
  es : List (Nat × Nat)
  start : Nat
  past : Option (Std.HashSet Nat)

def cache (es : List (Nat × Nat)) (n a : Nat) : PastCache :=
  ⟨es, a, pastF (adjOf es) n a⟩

def PastCache.get (q : PastCache) (b : Nat) : Bool :=
  match q.past with
  | some s => s.contains b
  | none => reachB q.es q.start b

theorem cache_get_eq (es : List (Nat × Nat)) (n a : Nat) :
    (cache es n a).get = reachB es a := by
  funext b
  rw [← reachA_eq (es := es) n a]
  unfold cache PastCache.get reachA
  cases pastF (adjOf es) n a <;> rfl

def staleMemo (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    List (ChangeId × List Path) :=
  let q := cache (depPairs S) (S.length + 1) c.id
  (S.filter fun c' => decide (c'.id ∈ M)).filterMap fun c' =>
    if c.reads.filter (· ∈ c'.writes) ≠ [] ∧ c'.id ≠ c.id ∧ q.get c'.id = false then
      some (c'.id, c.reads.filter (· ∈ c'.writes))
    else none

theorem staleMemo_eq (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    staleMemo S M c = staleByF S M c := by
  unfold staleMemo staleByF
  dsimp only
  rw [cache_get_eq]

def staleHMemo (st : FState) (X : HotIx) (c : Change R) : List (ChangeId × List Path) :=
  let M := (mainOf st).dropLast
  match c.deps with
  | [f] =>
    let k := X.mpos.getD f 0
    if M[k]? = some f ∧ X.lin[k]? = some true then
      staleByH (ixGet st) (fun p => X.ix.getD p []) (fun i => if i = c.id then none else some (X.mpos.getD i 0))
        (fun i => X.spos.getD i 0) (k + 1) (Forge.Thin.thin c)
    else staleIxH st (Forge.Thin.thin c)
  | _ => staleIxH st (Forge.Thin.thin c)

/-- **The baseline kept under a stable name** (POLICY-A; Kiran 2026-12-28,
conditional certify, approved 2026-12-29). -/
def staleHMemo_stock (st : FState) (X : HotIx) (c : Change R) : List (ChangeId × List Path) :=
  let M := (mainOf st).dropLast
  match c.deps with
  | [f] =>
    let k := X.mpos.getD f 0
    if M[k]? = some f ∧ X.lin[k]? = some true then
      staleByH (ixGet st) (fun p => X.ix.getD p []) (fun i => if i = c.id then none else some (X.mpos.getD i 0))
        (fun i => X.spos.getD i 0) (k + 1) (Forge.Thin.thin c)
    else staleMemo (Forge.Thin.storeOfT st) M (Forge.Thin.thin c)
  | _ => staleMemo (Forge.Thin.storeOfT st) M (Forge.Thin.thin c)

theorem staleHMemo_eq_stock (st : FState) (I : st.Inv) (X : HotIx) (c : Change R) :
    staleHMemo st X c = staleHMemo_stock st X c := by
  unfold staleHMemo staleHMemo_stock
  rcases c.deps with _ | ⟨f, _ | ⟨g, l⟩⟩ <;>
    simp only [staleIxH_eq I, staleMemo_eq] <;> rfl

theorem staleHMemo_eq (st : FState) (X : HotIx) (c : Change R) :
    staleHMemo st X c = staleH st X c := by
  simp only [staleHMemo, staleH]
  rfl

def report (st : FState) (X : HotIx) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  let M := mainOf st
  if M.getLast? ≠ some cid then .error s!"change {cid} is not the last landing" else
  match changeOf st cid with
  | none => .error s!"change {cid} is missing"
  | some c =>
    let sb := staleHMemo st X c
    let cf := (keys c).filter fun p => !headClean st p
    .ok (st, c, ⟨flagList (!sb.isEmpty) (!cf.isEmpty), sb, cf⟩)

theorem report_eq (st : FState) (X : HotIx) (cid : ChangeId) :
    report st X cid = reportDataOnH st X cid := by
  simp only [report, reportDataOnH, staleHMemo_eq]
  rfl

def lastRow (st : FState) (k : Nat) : List Flag :=
  match (mainOf st)[k]? with
  | some cid =>
    match report st (HotIx.build st) cid with
    | .ok (_, _, r) => r.flags
    | .error _ => stepFlags (storeOf st) (mainOf st) k
  | none => stepFlags (storeOf st) (mainOf st) k

theorem lastRow_eq (st : FState) (k : Nat) : lastRow st k = Agent.lastRow st k := by
  simp only [lastRow, Agent.lastRow, report_eq, hotRep]
  rfl

def extendRows (st : FState) (m : Nat) (rows : List (ChangeId × List Flag)) :
    List (ChangeId × List Flag) :=
  rows ++ (((mainOf st).drop m).zipIdx m).flatMap fun (i, k) =>
    rowOf i (if k + 1 = (mainOf st).length then lastRow st k else stepFlags (storeOf st) (mainOf st) k)

theorem extendRows_eq (st : FState) (m : Nat) (rows : List (ChangeId × List Flag)) :
    extendRows st m rows = Agent.extendRows st m rows := by
  simp only [extendRows, Agent.extendRows, lastRow_eq]

def resolveExtra (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) : Extra :=
  fun st _ c _ => resolveExtraOf now ws ids (itemsC (extendRows st m rows) st) c

theorem resolveExtra_eq (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    resolveExtra rows m now ws ids = resolveExtraT rows m now ws ids := by
  unfold resolveExtra resolveExtraT
  funext st S c r
  rw [extendRows_eq]

#print axioms report_eq
#print axioms extendRows_eq
end Mochi.Impl.Agent.ResolveReach
