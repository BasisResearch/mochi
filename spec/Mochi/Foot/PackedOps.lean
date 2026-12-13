import Mochi.Foot.CachedRepair
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

/-- A compact row uses only immediate naturals on normal store bounds. Zero
stamp is absent; unsupported IDs/positions retain the original reader. -/
structure PackedOp where
  a : Nat
  b : Nat
  stamp : Nat
  deriving Inhabited

def packedBase : Nat := 1073741824

def anchorOf (x : Nat) : Mochi.Lines.Anchor :=
  if x = 0 then .start else if x = 1 then .stop else .atom (x-2)

theorem anchorOf_key (a : Mochi.Lines.Anchor) : anchorOf (Mochi.Impl.Fast.aKey a) = a := by
  cases a <;> simp [anchorOf,Mochi.Impl.Fast.aKey]

def rawPack : Mochi.Lines.Raw → Nat × Nat
  | .ins u v => (2*Mochi.Impl.Fast.aKey u,Mochi.Impl.Fast.aKey v)
  | .del x => (2*x+1,0)

def rawUnpack (a b : Nat) : Mochi.Lines.Raw :=
  if a%2 = 0 then .ins (anchorOf (a/2)) (anchorOf b) else .del (a/2)

theorem rawUnpack_pack (r : Mochi.Lines.Raw) : rawUnpack (rawPack r).1 (rawPack r).2 = r := by
  cases r with
  | ins u v => simp [rawPack,rawUnpack,anchorOf_key]
  | del x => simp [rawPack,rawUnpack,Nat.add_div,Nat.add_mod]

def packOp (base : Nat) (co : COp) : PackedOp :=
  ⟨(rawPack co.raw).1,(rawPack co.raw).2,co.chg*base+co.pos+1⟩

def unpackOp (base x : Nat) (row : PackedOp) : Option COp :=
  if row.stamp = 0 then none else
    some ⟨x,rawUnpack row.a row.b,(row.stamp-1)/base,(row.stamp-1)%base⟩

theorem unpackOp_pack (base : Nat) (co : COp) (hp : co.pos < base) : unpackOp base co.id (packOp base co) = some co := by
  have hb : 0 < base := Nat.lt_of_le_of_lt (Nat.zero_le _) hp
  have hd : (co.chg*base+co.pos)/base = co.chg := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hp, Nat.zero_add]
  have hm : (co.chg*base+co.pos)%base = co.pos := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]
  simp only [unpackOp,packOp,Nat.add_sub_cancel,hd,hm,rawUnpack_pack]
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]

def packedRead (base : Nat) (rows : Array PackedOp) (x : Nat) : Option COp := (rows[x]?).bind (unpackOp base x)

def packedStep (base : Nat) (rows : Array PackedOp) (co : COp) : Array PackedOp :=
  if co.pos < base then rows.setIfInBounds co.id (packOp base co) else rows

theorem packedStep_sub (base : Nat) (op : Nat → Option COp) (rows : Array PackedOp) (co : COp)
    (H : ∀ x c, packedRead base rows x = some c → op x = some c) (hc : op co.id = some co) :
    ∀ x c, packedRead base (packedStep base rows co) x = some c → op x = some c := by
  intro x c he
  unfold packedStep at he
  split at he
  · next hp =>
    simp only [packedRead,Array.getElem?_setIfInBounds] at he
    split at he
    · next hx =>
      split at he
      · rw [← hx] at he ⊢
        simp only [Option.bind_some,unpackOp_pack base co hp,Option.some.injEq] at he
        subst c
        exact hc
      · cases he
    · exact H x c he
  · exact H x c he

def packedOps (base : Nat) (ops : List COp) (n : Nat) : Array PackedOp :=
  ops.foldl (packedStep base) (Array.replicate n ⟨0,0,0⟩)

theorem packedOps_sub (base : Nat) (op : Nat → Option COp) (ops : List COp) (n : Nat)
    (H : ∀ co ∈ ops, op co.id = some co) :
    ∀ x c, packedRead base (packedOps base ops n) x = some c → op x = some c := by
  have aux (xs : List COp) (rows : Array PackedOp)
      (h : ∀ x c, packedRead base rows x = some c → op x = some c)
      (hxs : ∀ co ∈ xs, op co.id = some co) :
      ∀ x c, packedRead base (xs.foldl (packedStep base) rows) x = some c → op x = some c := by
    induction xs generalizing rows with
    | nil => exact h
    | cons co xs ih =>
      exact ih (packedStep base rows co) (packedStep_sub base op rows co h (hxs co (by simp)))
        (fun c hc => hxs c (by simp [hc]))
  apply aux ops (Array.replicate n ⟨0,0,0⟩) ?_ H
  intro x c he
  simp only [packedRead,Array.getElem?_replicate] at he
  split at he <;> cases he

structure PackedIndex where
  rows : Array PackedOp

@[noinline] def makePacked (get : Nat → Option CObj) (order : List Nat) (limit : Nat) : PackedIndex :=
  ⟨order.foldl (fun rows c => ((get c).toList.flatMap objOps).foldl (packedStep packedBase) rows)
    (Array.replicate (min (8*1024*1024) limit) ⟨0,0,0⟩)⟩

theorem makePacked_eq (get : Nat → Option CObj) (order : List Nat) (limit : Nat) :
    (makePacked get order limit).rows =
      packedOps packedBase (order.flatMap fun c => (get c).toList.flatMap objOps) (min (8*1024*1024) limit) := by
  simp only [makePacked,packedOps,List.foldl_flatMap]

@[noinline] def packedOp (back : Nat → Option COp) (index : PackedIndex) (x : Nat) : Option COp :=
  (packedRead packedBase index.rows x).or (back x)

/-- Graph ordering needs the stamp but never the decoded operation. -/
@[noinline] def packedStamp (back : Nat → Option COp) (index : PackedIndex) (x : Nat) : Option OpStamp :=
  match index.rows[x]? with
  | none => (back x).map opStamp
  | some row => if row.stamp = 0 then (back x).map opStamp else
      some ⟨(row.stamp-1)/packedBase,(row.stamp-1)%packedBase⟩

theorem packedStamp_eq (back : Nat → Option COp) (index : PackedIndex) (x : Nat) :
    packedStamp back index x = (packedOp back index x).map opStamp := by
  unfold packedStamp packedOp packedRead
  cases h : index.rows[x]? with
  | none => rfl
  | some row =>
    simp only [Option.bind_some,unpackOp]
    split <;> rfl

theorem packedOp_eq (get : Nat → Option CObj) (order : List Nat) (limit : Nat) (back : Nat → Option COp)
    (H : ∀ co ∈ (order.flatMap fun c => (get c).toList.flatMap objOps), back co.id = some co) :
    packedOp back (makePacked get order limit) = back := by
  funext x
  simp only [packedOp,makePacked_eq]
  let ops := order.flatMap fun c => (get c).toList.flatMap objOps
  have h := packedOps_sub packedBase back ops (min (8*1024*1024) limit) H
  cases hc : packedRead packedBase (packedOps packedBase ops (min (8*1024*1024) limit)) x with
  | none => rfl
  | some co => exact (h x co hc).symm

#print axioms packedOp_eq
end Mochi.Foot
