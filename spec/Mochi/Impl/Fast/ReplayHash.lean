import Mochi.Impl.Fast.ReplayLinear
namespace Mochi.Impl.Fast
open Mochi.Impl Mochi.Impl.Cli

def objectHashCache (xs : List (Cli.Hash × ByteArray)) : Std.HashMap Cli.Hash ByteArray :=
  xs.foldr (fun kv m => m.insert kv.1 kv.2) {}

theorem objectHashCache_get (xs : List (Cli.Hash × ByteArray)) (h : Cli.Hash) :
    (objectHashCache xs)[h]? = (⟨xs⟩ : FObjs).get h := by
  induction xs with
  | nil => simp [objectHashCache,FObjs.get,List.lookup]
  | cons kv xs ih =>
    change ((objectHashCache xs).insert kv.1 kv.2)[h]? = _
    rw [Std.HashMap.getElem?_insert,ih]
    by_cases he : kv.1 = h
    · subst h; simp [FObjs.get,List.lookup]
    · have hl : (kv.1 == h) = false := beq_eq_false_iff_ne.2 he
      have hr : @BEq.beq Cli.Hash instBEqOfDecidableEq h kv.1 = false :=
        by
          change decide (h = kv.1) = false
          simp [Ne.symm he]
      simp only [FObjs.get,List.lookup,hl,hr,Bool.false_eq_true,ite_false]

namespace FState

def replayHashStep (cache : Std.HashMap Cli.Hash ByteArray) (s : FState)
    (r : Record Cli.Hash) : Except String FState :=
  let log := s.log
  match r with
  | .submit h => do
    let some o := cache[h]?.bind cobjB.decode | throw "missing or undecodable object"
    let some t := s.submit o | throw s!"duplicate change {o.id}"
    pure {t with log := log ++ [.submit h]}
  | .land c => do
    let some t := s.land c | throw s!"cannot land change {c}"
    pure {t with log := log ++ [.land c]}

theorem replayHashStep_eq (cache : Std.HashMap Cli.Hash ByteArray) (s : FState)
    (hC : ∀ h, cache[h]? = s.objs.get h) (r) : replayHashStep cache s r = replay s r := by
  rw [← replayCObjB_eq]
  cases r <;> simp only [replayHashStep,replayCObjB,hC,FObjs.getCObjB] <;> rfl

def replayHashGo (cache : Std.HashMap Cli.Hash ByteArray) :
    List (Record Cli.Hash) → FState → List (Record Cli.Hash) → Except String FState
  | [], s, rev => .ok {s with log := rev.reverse}
  | r :: rs, s, rev => do
    let t ← replayHashStep cache {s with log := []} r
    replayHashGo cache rs t (r :: rev)

theorem replayHashGo_eq (cache : Std.HashMap Cli.Hash ByteArray) (rs : List (Record Cli.Hash))
    (s : FState) (rev) (hC : ∀ h, cache[h]? = s.objs.get h) :
    replayHashGo cache rs s rev = replayLinearGo rs s rev := by
  induction rs generalizing s rev with
  | nil => rfl
  | cons r rs ih =>
    simp only [replayHashGo,replayLinearGo]
    rw [replayHashStep_eq cache {s with log := []} (fun h => hC h) r]
    cases hr : replay {s with log := []} r with
    | error e => rfl
    | ok t =>
      simp only [bind,Except.bind]
      apply ih
      intro h
      rw [replay_objs hr]
      exact hC h

def replayHash (rs : List (Record Cli.Hash)) (s : FState) : Except String FState :=
  let cache := objectHashCache s.objs.objs
  replayHashGo cache rs s s.log.reverse

theorem replayHash_eq (rs : List (Record Cli.Hash)) (s : FState) :
    replayHash rs s = rs.foldlM replay s := by
  rw [replayHash,replayHashGo_eq _ _ _ _ (fun h => objectHashCache_get s.objs.objs h)]
  exact replayLinear_eq rs s

#print axioms replayHash_eq
end FState
end Mochi.Impl.Fast

namespace Mochi.Impl.Fast
open Mochi.Impl Mochi.Impl.Cli
structure ObjectBuilder where
  objects : FObjs
  cache : Std.HashMap Cli.Hash ByteArray

def ObjectBuilder.Valid (B : ObjectBuilder) : Prop := ∀ h, B.cache[h]? = B.objects.get h

def ObjectBuilder.put (B : ObjectBuilder) (b : ByteArray) : Option ObjectBuilder :=
  let h := objHashB b
  match B.cache[h]? with
  | some prior => if eqB prior b then some B else none
  | none => some ⟨⟨(h,b)::B.objects.objs⟩,B.cache.insert h b⟩

theorem ObjectBuilder.put_eq (B : ObjectBuilder) (hB : B.Valid) (b : ByteArray) :
    (B.put b).map (·.objects) = (FObjs.putB b B.objects).map (·.2) := by
  unfold ObjectBuilder.put FObjs.putB
  dsimp only
  rw [hB]
  cases hr : B.objects.get (objHashB b) with
  | none => rfl
  | some prior =>
    simp only [hr]
    cases hb : eqB prior b <;> rfl

theorem ObjectBuilder.put_valid (B : ObjectBuilder) (hB : B.Valid) (b : ByteArray)
    (next : ObjectBuilder) (hp : B.put b = some next) : next.Valid := by
  unfold ObjectBuilder.put at hp
  dsimp only at hp
  generalize hsh : objHashB b = key at hp
  split at hp
  · split at hp
    · cases hp; exact hB
    · cases hp
  · cases hp
    intro k
    calc
      _ = (objectHashCache ((key,b)::B.objects.objs))[k]? := by
        change (B.cache.insert (key) b)[k]? =
          ((objectHashCache B.objects.objs).insert (key) b)[k]?
        simp only [Std.HashMap.getElem?_insert]
        split
        · rfl
        · exact (hB k).trans (objectHashCache_get B.objects.objs k).symm
      _ = _ := objectHashCache_get ((key,b)::B.objects.objs) k

theorem ObjectBuilder.fold_eq (bs : List ByteArray) (B : ObjectBuilder) (hB : B.Valid) :
    (bs.foldlM ObjectBuilder.put B).map (·.objects) =
      bs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) B.objects := by
  induction bs generalizing B with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldlM_cons]
    rw [← ObjectBuilder.put_eq B hB b]
    cases hp : B.put b with
    | none => rfl
    | some next =>
      simp only [Option.map_some,bind,Option.bind]
      exact ih next (ObjectBuilder.put_valid B hB b next hp)

def buildObjectsHash (bs : List ByteArray) : Option FObjs :=
  (bs.foldlM ObjectBuilder.put ⟨{},{}⟩).map (·.objects)

theorem buildObjectsHash_eq (bs : List ByteArray) :
    buildObjectsHash bs = bs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) {} := by
  apply ObjectBuilder.fold_eq
  intro h
  simp [FObjs.get,List.lookup]

namespace FState

def loadHash (ob lb : ByteArray) : Except String FState := do
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildObjectsHash objs
    | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  replayHash rs { (default : FState) with objs := os }

theorem loadHash_eq (ob lb : ByteArray) : loadHash ob lb = loadLinear ob lb := by
  simp only [loadHash,loadLinear,buildObjectsHash_eq,replayHash_eq,replayLinear_eq]
  rfl

#print axioms loadHash_eq
end FState
end Mochi.Impl.Fast
