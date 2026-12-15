import Mochi.Foot.FlatBootReuse

/-! Fill only missing compact metadata with the exact old fallback. Existing
positive entries, including arbitrary ones, are retained. Every lookup and the
complete flat-cache producer are unchanged on all inputs. -/
namespace Mochi.Foot.FlatBootWarm
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Foot Mochi.Foot.FlatBootReuse
set_option maxHeartbeats 2000000

def fillOne (get : Nat → Option CObj) (cache : KeyCache) (c : Nat) : KeyCache :=
  match cache.entries[c]? with
  | some _ => cache
  | none => match get c with
    | none => cache
    | some o => ⟨cache.entries.insert c (changeKeys o)⟩

theorem fillOne_reads (get : Nat → Option CObj) (cache : KeyCache) (c : Nat) :
    readKeysCache get (fillOne get cache c) = readKeysCache get cache := by
  funext i
  unfold fillOne
  cases hc : cache.entries[c]? with
  | some m => rfl
  | none =>
    cases ho : get c with
    | none => rfl
    | some o =>
      simp only [readKeysCache,Std.HashMap.getElem?_insert]
      by_cases hi : c = i
      · subst i
        simp only [beq_self_eq_true,↓reduceIte,Option.some_or,hc,Option.none_or,ho,Option.map_some]
      · simp [hi,Ne.symm hi]

def fill (get : Nat → Option CObj) (order : List Nat) (cache : KeyCache) : KeyCache :=
  order.foldl (fillOne get) cache

theorem fill_reads (get : Nat → Option CObj) (order : List Nat) (cache : KeyCache) :
    readKeysCache get (fill get order cache) = readKeysCache get cache := by
  induction order generalizing cache with
  | nil => rfl
  | cons c cs ih =>
    exact (ih (fillOne get cache c)).trans (fillOne_reads get cache c)

theorem deps_from_keys (cache : KeyCache) (R : Rd) (c : Nat) :
    cachedDeps cache R c = ((readKeysCache R.obj cache c).map (·.deps)).getD [] := by
  unfold cachedDeps readKeysCache
  cases hc : cache.entries[c]? with
  | some m => rfl
  | none => cases ho : R.obj c <;> simp only [readDeps,ho,Option.none_or,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,changeKeys]

theorem deps_congr (a b : KeyCache) (R : Rd)
    (h : readKeysCache R.obj a = readKeysCache R.obj b) : cachedDeps a R = cachedDeps b R := by
  funext c
  simp only [deps_from_keys,h]

theorem snapshot_congr (a b : KeyCache) (R : Rd)
    (h : readKeysCache R.obj a = readKeysCache R.obj b) : snapshotKeysReader a R = snapshotKeysReader b R := by
  unfold snapshotKeysReader snapshotMapKeys snapshotStepKeys snapshotOwnKeys snapshotTreeReader
  simp only [h,deps_congr a b R h]

theorem parent_congr (a b : KeyCache) (R : Rd)
    (h : readKeysCache R.obj a = readKeysCache R.obj b) : flatParent a R = flatParent b R := by
  unfold flatParent snapshotWrites
  rw [deps_congr a b R h,h]

theorem saved_congr (a b : KeyCache) (R : Rd)
    (h : readKeysCache R.obj a = readKeysCache R.obj b) (old : Option FlatSaved) (c : Nat) :
    buildFlatSavedDeltaKeys a R old c = buildFlatSavedDeltaKeys b R old c := by
  unfold buildFlatSavedDeltaKeys
  rw [snapshot_congr a b R h]
  let S := snapshotKeysReader b R
  have hS : readKeysCache S.obj a = readKeysCache S.obj b := h
  change buildFlatSavedDelta a S old c = buildFlatSavedDelta b S old c
  unfold buildFlatSavedDelta flatPathsIncremental buildFlatDeltaFiles flatDeltaFile entryDeltaRd
  simp only [parent_congr a b S hS,hS]

theorem build_congr (a b : KeyCache) (R : Rd)
    (h : readKeysCache R.obj a = readKeysCache R.obj b) (old : Option SavedRows) (c : Nat) :
    FlatBootReuse.build a R old c = FlatBootReuse.build b R old c := by
  unfold FlatBootReuse.build
  rw [saved_congr a b R h]

/-- Guard before filling: a publication at the same base does no metadata work. -/
def advanceFilled (cache : KeyCache) (R : Rd) (old : Option SavedRows) : Option SavedRows :=
  match R.main.back? with
  | none => none
  | some c => match old with
    | some r => if r.1 == c then some r else some (FlatBootReuse.build (fill R.obj R.storeOrder.toList cache) R old c)
    | none => some (FlatBootReuse.build (fill R.obj R.storeOrder.toList cache) R none c)

theorem advanceFilled_eq (cache : KeyCache) (R : Rd) (old : Option SavedRows) :
    advanceFilled cache R old = advance cache R old := by
  unfold advanceFilled advance
  simp only [build_congr _ cache R (fill_reads R.obj R.storeOrder.toList cache)]
  cases R.main.back? <;> cases old <;> rfl

@[csimp] theorem advance_eq_filled : @advance = @advanceFilled := by
  funext cache R old
  exact (advanceFilled_eq cache R old).symm

#print axioms fillOne_reads
#print axioms fill_reads
#print axioms deps_from_keys
#print axioms deps_congr
#print axioms snapshot_congr
#print axioms parent_congr
#print axioms saved_congr
#print axioms build_congr
#print axioms advanceFilled_eq
#print axioms advance_eq_filled
end Mochi.Foot.FlatBootWarm
