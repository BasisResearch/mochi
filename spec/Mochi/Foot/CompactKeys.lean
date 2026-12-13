import Mochi.Foot.CachedRepair
import Mochi.Hot.Grow
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

def groupLineIds (es : List CEdit) : Std.TreeMap Path (List Nat) compare :=
  es.foldr (fun ed g => match ed with
    | .line k ks i _ => g.insert (k::ks) (i :: g.getD (k::ks) [])
    | .tree .. => g) ∅

theorem groupLineIds_getD : ∀ (es : List CEdit) (p : Path),
    (groupLineIds es).getD p [] = (FState.lineOpsAt es p).map (·.1)
  | [], p => by simp [groupLineIds,FState.lineOpsAt,Std.TreeMap.getD_emptyc]
  | ed::es,p => by
    have ih := groupLineIds_getD es p
    unfold groupLineIds FState.lineOpsAt at ih ⊢
    rw [List.foldr_cons,List.filterMap_cons]
    cases ed with
    | tree i r => exact ih
    | line k ks i r =>
      simp only
      rw [Std.TreeMap.getD_insert]
      by_cases h : k::ks = p
      · subst p; simp [ih]
      · have hc : compare (k::ks) p ≠ .eq := fun e => h (Std.compare_eq_iff_eq.1 e)
        simp [hc,h,ih]

def addWriteRun (p : Path) : List (Path × Nat) → List (Path × Nat)
  | [] => [(p,1)]
  | (q,n)::rs => if p == q then (q,n+1)::rs else (p,1)::(q,n)::rs

def writeRuns (ps : List Path) : List (Path × Nat) := ps.foldr addWriteRun []
def expandWriteRuns (rs : List (Path × Nat)) : List Path := rs.flatMap fun (p,n) => List.replicate n p

theorem expandWriteRuns_add (p : Path) (rs : List (Path × Nat)) :
    expandWriteRuns (addWriteRun p rs) = p :: expandWriteRuns rs := by
  cases rs with
  | nil => rfl
  | cons row rs =>
    obtain ⟨q,n⟩ := row
    by_cases h : p = q
    · subst p; simp [addWriteRun,expandWriteRuns,List.replicate_succ]
    · simp [addWriteRun,expandWriteRuns,h]

theorem expandWriteRuns_eq (ps : List Path) : expandWriteRuns (writeRuns ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [writeRuns,List.foldr_cons,expandWriteRuns_add,← writeRuns,ih]

structure ChangeKeys where
  id : Nat
  deps : List Nat
  tree : List CEdit
  lines : Std.TreeMap Path (List Nat) compare
  info : Meta
  writes : List (Path × Nat)

def changeKeys (o : CObj) : ChangeKeys :=
  ⟨o.id,o.deps,atKey o.edits [],groupLineIds o.edits,o.info,writeRuns (o.edits.map (·.key))⟩

structure KeyCache where
  entries : Std.HashMap Nat ChangeKeys

@[noinline] def makeKeys (get : Nat → Option CObj) (order : List Nat) : KeyCache :=
  ⟨KeyEnv.buildMap (fun i => (get i).map changeKeys) order⟩

@[noinline] def readKeysCache (get : Nat → Option CObj) (cache : KeyCache) (i : Nat) : Option ChangeKeys :=
  cache.entries[i]?.or ((get i).map changeKeys)

theorem readKeysCache_eq (get : Nat → Option CObj) (order : List Nat) :
    readKeysCache get (makeKeys get order) = fun i => (get i).map changeKeys := by
  funext i
  have h := KeyEnv.buildMap_inv (fun j => (get j).map changeKeys) order {} (fun _ => .inl (by simp)) i
  change (KeyEnv.buildMap (fun j => (get j).map changeKeys) order)[i]? = none ∨
    (KeyEnv.buildMap (fun j => (get j).map changeKeys) order)[i]? = (get i).map changeKeys at h
  rcases h with h|h <;> simp only [readKeysCache,makeKeys,h,Option.none_or,Option.or_self]

def keyLineIds (get : Nat → Option ChangeKeys) (i : Nat) : Path → List Nat
  | [] => []
  | k::ks => ((get i).map (fun o => o.lines.getD (k::ks) [])).getD []

theorem keyLineIds_eq (R : Rd) :
    keyLineIds (fun i => (R.obj i).map changeKeys) = lidsOf R := by
  funext i p
  cases p with
  | nil => rfl
  | cons k ks =>
    cases h : R.obj i with
    | none => simp [keyLineIds,lidsOf,h]
    | some o =>
      simp only [keyLineIds,lidsOf,h,Option.map_some,Option.getD_some,changeKeys,groupLineIds_getD]
      change (lopsOf o (k::ks)).map (·.1) = _
      rw [lopsOf_eq,List.map_map]
      rfl

#print axioms groupLineIds_getD
#print axioms readKeysCache_eq
#print axioms keyLineIds_eq
end Mochi.Foot
