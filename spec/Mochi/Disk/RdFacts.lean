import Mochi.Disk.HeadRead
import Mochi.Disk.KeyLsm
import Mochi.Disk.OwnSearch
import Mochi.Impl.Fast.Proof.CliIOF
/-! Small metadata and mapped-object lookup equations, including unsubmitted objects. -/
namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def listedD (ob lb : ByteArray) : List CObj :=
  (orderD (ixL ob lb)).filterMap (changeAt ob (ixL ob lb))

theorem listedD_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) : listedD ob lb = Mochi.Forge.LogF.objsOf st := by
  have hlL := hl
  rw [loadB_eq] at hlL
  unfold listedD
  rw [storeOrder_eqD hl]
  have hg : changeAt ob (ixL ob lb) = fun i => st.changes[i]? := by
    funext i
    exact changeAt_eq hl i
  rw [hg]
  rfl

theorem scanned_small_eq {ob lb : ByteArray} {st : FState} {S : Small}
    (hl : FState.loadB ob lb = .ok st) (hs : bootScan ob lb = .ok S) : Sim S st := by
  have h := bootScan_sim ob lb
  simpa only [hl,hs,SimE] using h

theorem get_isSome_lookup (s : FObjs) (h : Cli.Hash) :
    (s.get h).isSome = (s.objs.lookup h).isSome := by
  apply Bool.eq_iff_iff.2
  simp only [FObjs.get,Option.isSome_iff_ne_none,ne_eq,List.lookup_eq_none_iff]
  simp only [bne_iff_ne]

theorem hasObj_locs {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (h : Cli.Hash) :
    ((objLocs ob).find? (fun x => x.1 == h)).isSome = (st.objs.objs.lookup h).isSome := by
  have hlL := hl
  rw [loadB_eq] at hlL
  obtain ⟨ps,rs,hf,hp,_,_⟩ := FState.load_ok hlL
  change ps.foldlM (fun s b => (FObjs.put b s).map (·.2)) {} = some st.objs at hp
  have hg := get_foldl_put ps {} st.objs hp h
  rw [get_empty,Option.none_or] at hg
  have ho := congrArg Option.isSome ((LOK_base ob).find h)
  simp only [Option.isSome_map,hf] at ho
  have hh := congrArg Option.isSome hg
  simp only [Option.isSome_map] at hh
  rw [get_isSome_lookup] at hh
  exact ho.trans hh.symm

def hashSet (locs : List (Cli.Hash × Nat × Nat)) : Std.HashSet Cli.Hash :=
  Std.HashSet.ofList (locs.map (·.1))

theorem hashSet_contains (locs : List (Cli.Hash × Nat × Nat)) (h : Cli.Hash) :
    (hashSet locs).contains h = (locs.find? (fun x => x.1 == h)).isSome := by
  apply Bool.eq_iff_iff.2
  simp only [hashSet,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_map,List.find?_isSome,beq_iff_eq]

theorem hashSet_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (h : Cli.Hash) :
    (hashSet (objLocs ob)).contains h = (st.objs.objs.lookup h).isSome := by
  rw [hashSet_contains,hasObj_locs hl]
end Mochi.Disk
namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def ownRowsScan (get : Nat → Option CObj) (order : List Nat) : Array (Nat × ChangeId) :=
  (order.filterMap fun i => (get i).bind fun o => o.texts.head?.map fun t => (t.1,o.id)).toArray

theorem ownRowsScan_eq (get : Nat → Option CObj) (order : List Nat) :
    (ownRowsScan get order).toList = ownRows (order.filterMap get) := by
  simp only [ownRowsScan,List.toList_toArray,ownRows,List.filterMap_filterMap]

def monoState (get : Nat → Option CObj) (order : List Nat) (s : Bool × Option Nat) : Bool × Option Nat :=
  order.foldl (fun s i => match get i with
    | none => s
    | some o => o.texts.foldl (fun s t => monoF s t.1) s) s

theorem monoState_eq (get : Nat → Option CObj) (order : List Nat) (s : Bool × Option Nat) :
    monoState get order s = (textIds (order.filterMap get)).foldl monoF s := by
  induction order generalizing s with
  | nil => rfl
  | cons i ids ih =>
    cases hg : get i <;> simp only [monoState,List.foldl_cons,hg,List.filterMap_cons,
      Option.isSome_none,Option.isSome_some,Option.get_some,List.flatMap_cons,
      textIds,List.flatMap_nil,List.foldl_nil,List.foldl_append,List.foldl_map]
    · exact ih s
    · exact ih _

def monoTexts (get : Nat → Option CObj) (order : List Nat) : Bool :=
  (monoState get order (true,none)).1

def ownerSorted (a : Array (Nat × ChangeId)) : Bool :=
  chainB (fun u v => decide (u ≤ v)) (a.toList.map (·.1))

def lastTextScan (get : Nat → Option CObj) (order : List Nat) (x : Nat) : Option ByteArray :=
  order.reverse.findSome? fun i => (get i).bind fun o => o.texts.lookup x

theorem lastTextScan_eq (get : Nat → Option CObj) (order : List Nat) (x : Nat) :
    lastTextScan get order x = lastText (order.filterMap get) x := by
  unfold lastTextScan lastText
  rw [← List.filterMap_reverse]
  simp only [← List.head?_filterMap,List.filterMap_filterMap]

def textRead (get : Nat → Option CObj) (order : List Nat) (rows : Array (Nat × ChangeId))
    (mono sorted : Bool) (x : Nat) : Option ByteArray :=
  if mono && sorted then (ownerOfA rows x).bind fun c => (get c).bind fun o => o.texts.lookup x
  else lastTextScan get order x

theorem textRead_eq (get : Nat → Option CObj) (order : List Nat) (rows : Array (Nat × ChangeId))
    (mono sorted : Bool) (hrows : rows.toList = ownRows (order.filterMap get))
    (hm : mono = monoTexts get order) (hs : sorted = ownerSorted rows)
    (hg : ∀ o ∈ order.filterMap get, get o.id = some o) (x : Nat) :
    textRead get order rows mono sorted x = lastText (order.filterMap get) x := by
  unfold textRead
  split
  · next h =>
    have hh : mono = true ∧ sorted = true := by simpa only [Bool.and_eq_true] using h
    have hmono : TextMono (order.filterMap get) := by
      have hmt : monoTexts get order = true := hm.symm.trans hh.1
      unfold monoTexts at hmt
      rw [monoState_eq] at hmt
      exact (monoF_pairwise _ true none hmt).2.2
    have hsort : SortedA rows := sortedA_of_chain rows (hs.symm.trans hh.2)
    rw [ownerOfA_eq rows hsort,hrows]
    exact (lastText_own get _ hmono hg x).symm
  · exact lastTextScan_eq get order x
end Mochi.Disk

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def cacheObject (get : Nat → Option CObj) (i : Option Nat) : Nat → Option CObj :=
  match i with
  | none => get
  | some n => let cached := get n; fun x => if x == n then cached else get x

theorem cacheObject_eq (get : Nat → Option CObj) (i : Option Nat) : cacheObject get i = get := by
  funext x
  cases i with
  | none => rfl
  | some n => simp only [cacheObject]; split <;> simp_all
end Mochi.Disk

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

structure ObjectCache where
  key : Option Nat
  value : Option CObj
@[noinline] def makeObjectCache (get : Nat → Option CObj) (i : Option Nat) : ObjectCache :=
  ⟨i,i.bind get⟩
def readObjectCache (get : Nat → Option CObj) (c : ObjectCache) (x : Nat) : Option CObj :=
  if c.key == some x then c.value else get x

theorem readObjectCache_eq (get : Nat → Option CObj) (i : Option Nat) :
    readObjectCache get (makeObjectCache get i) = get := by
  funext x
  cases i with
  | none => rfl
  | some n =>
    by_cases h : n = x
    · subst n; simp [readObjectCache,makeObjectCache]
    · simp [readObjectCache,makeObjectCache,h]
end Mochi.Disk

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

structure TextCache where
  key : Option Nat
  texts : Std.HashMap Nat ByteArray
@[noinline] def makeTextCache (get : Nat → Option CObj) (key : Option Nat) : TextCache :=
  ⟨key, (key.bind get).toList.foldl (fun _ o => o.texts.foldr (fun p m => m.insert p.1 p.2) {}) {}⟩

theorem makeTextCache_hit (get : Nat → Option CObj) (c x : Nat) :
    (makeTextCache get (some c)).texts[x]? = (get c).bind (fun o => o.texts.lookup x) := by
  cases hc : get c with
  | none => simp [makeTextCache,hc]
  | some o => simp [makeTextCache,hc,foldr_ins_get]

def textReadCached (get : Nat → Option CObj) (order : List Nat) (rows : Array (Nat × ChangeId))
    (mono sorted : Bool) (C : TextCache) (x : Nat) : Option ByteArray :=
  if mono && sorted then
    (ownerOfA rows x).bind fun c =>
      if C.key == some c then C.texts[x]? else (get c).bind fun o => o.texts.lookup x
  else lastTextScan get order x

theorem textReadCached_eq (get : Nat → Option CObj) (order : List Nat) (rows : Array (Nat × ChangeId))
    (mono sorted : Bool) (key : Option Nat) :
    textReadCached get order rows mono sorted (makeTextCache get key) = textRead get order rows mono sorted := by
  funext x
  unfold textReadCached textRead
  split
  · cases hc : ownerOfA rows x with
    | none => rfl
    | some c =>
      simp only [Option.bind_some]
      by_cases hk : key = some c
      · subst key
        simp only [makeTextCache,beq_self_eq_true,↓reduceIte]
        exact makeTextCache_hit get c x
      · have he : ((makeTextCache get key).key == some c) = false := by
          simp [makeTextCache,hk]
        rw [he]
        rfl
  · rfl
end Mochi.Disk

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def uncachedOps (O : OpTable) : OpTable := {O with cache := {}}

theorem opRd_uncached_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (obj : Nat → Option CObj)
    (ho : ∀ i, obj i = st.changes[i]?) (O : OpTable) (hO : O = opTable (Mochi.Forge.LogF.objsOf st)) :
    opRd obj (uncachedOps O) = opRd obj O := by
  funext x
  have h := opRdBase_eq hl I obj ho O hO x
  have h' := opRd_eq hl I obj ho O hO x
  have he : opRd obj (uncachedOps O) x = opRdBase obj O x := by
    simp only [opRd,uncachedOps,Std.HashMap.getElem?_empty]
    rfl
  rw [he,h,h']

theorem snapRd_op_congr (obj : Nat → Option CObj) (writers : Path → List Nat) (main : Array Nat)
    (O P : OpTable) (horder : O.order = P.order) (hop : opRd obj O = opRd obj P)
    (A : Std.HashMap Nat NSet) (D : Std.HashMap Nat (List Nat)) :
    snapRd obj writers main O A D = snapRd obj writers main P A D := by
  have hc : ∀ C : Std.HashMap Nat COp, cacheLookup C obj O = cacheLookup C obj P := by
    intro C
    funext x
    unfold cacheLookup
    rw [hop]
  funext i p
  simp only [snapRd,snapMapIndexed,horder,hc]

theorem snapRd_uncached_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (obj : Nat → Option CObj)
    (ho : ∀ i, obj i = st.changes[i]?) (O : OpTable) (hO : O = opTable (Mochi.Forge.LogF.objsOf st))
    (writers : Path → List Nat) (main : Array Nat)
    (A : Std.HashMap Nat NSet) (D : Std.HashMap Nat (List Nat)) :
    snapRd obj writers main (uncachedOps O) A D = snapRd obj writers main O A D :=
  snapRd_op_congr obj writers main (uncachedOps O) O rfl (opRd_uncached_eq hl I obj ho O hO) A D
end Mochi.Disk
