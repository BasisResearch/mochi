import Mochi.Disk.RdDisk
import Mochi.Disk.IxFile
import Mochi.Disk.IndexB
import Mochi.Disk.IxGrow
import Mochi.Impl.BCodec

/-!
# C31-G7: a stamp for the footprint tables, so a boot reuses them

`mochid --footprint` rebuilds the mapped writer tables at every boot: on Cove
(16,894 changes) that is 67 s of a 105 s boot -- the writer map, the writer
cells and the tables -- while the store scan itself is 25 s. The tables are
already written whole into `.mochi/footprint`, and `KeyLsm` already proves the
base/delta design they were built for: the tables hold the writers of the
**first `base` changes in store order**, and the changes after them are read
from the objects through the mapped index (`writers_split`, `writersLsm_eq`).
So a boot does not have to rebuild them; it has to know **which files they were
written from**.

That is this stamp, written beside the tables:

* `objLen`, `logLen`, `logH`: the two store files the tables were written from,
  by length and by a hash of the covered log prefix. The store files are
  append-only (the WAL machine), so a later boot of the same store finds those
  bytes as a prefix; a different or rewritten store does not match and the
  tables are rebuilt.
* `base`, `buckets`: what the tables hold, which is exactly what
  `RdTables.Written` is stated about.
* `mono`, `owners`: the two whole-store values `Written` also pins
  (`monoTexts`, `ownRows`), for the covered prefix; the boot extends them over
  the changes after `base`, decoding only those.

The hash is the same kind of binding the daemon's flags table already uses for
its rows (`FlagsKept`: the log's length and `logHash` of that prefix, then no
replay at boot). It identifies the store, it is not a proof: `stamp_written`
takes the prefix equality as a hypothesis, and the daemon discharges it by the
length and hash check. A damaged table is refused by the reader's own bounds
checks (`Disk.Guard`), as before.
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Codec Mochi.Foot

/-- What the footprint tables in `.mochi/footprint` were written from. -/
structure FootStamp where
  /-- `.mochi/objects`' length then. -/
  objLen : Nat
  /-- A hash of that objects prefix. -/
  objH : Nat
  /-- `.mochi/log`'s length then. -/
  logLen : Nat
  /-- A hash of that log prefix. -/
  logH : Nat
  /-- A hash of `encIx` of the covered index entries, so a boot can tell that
  the index's first `base` entries are the ones the tables were written from. -/
  ixH : Nat
  /-- How many changes of the store order the tables hold. -/
  base : Nat
  /-- The tables' bucket count. -/
  buckets : Nat
  /-- `monoState` over the covered changes: whether the text ids rise, and the
  last one, so a boot carries it over the rest (`monoState_split`). -/
  monoB : Bool
  monoPrev : Option Nat
  /-- `ownRows` over the covered changes (`ownRowsScan_split`). -/
  owners : List (Nat × ChangeId)
deriving Repr, DecidableEq, Inhabited

/-- The stamp as bytes (`Codec`, so the round trip is the codec's own). -/
def stampC : Codec FootStamp :=
  Codec.iso
    (Codec.prod Codec.nat (Codec.prod Codec.nat (Codec.prod Codec.nat (Codec.prod Codec.nat
      (Codec.prod Codec.nat (Codec.prod Codec.nat (Codec.prod Codec.nat (Codec.prod Codec.bool
        (Codec.prod (Codec.option Codec.nat) (Codec.list (Codec.prod Codec.nat Codec.nat)))))))))))
    (fun (a, b, c, d, e, f, g, h, i, j) => ⟨a, b, c, d, e, f, g, h, i, j⟩)
    (fun s => (s.objLen, s.objH, s.logLen, s.logH, s.ixH, s.base, s.buckets, s.monoB,
      s.monoPrev, s.owners))
    (fun _ => rfl)

/-- The same encoding, written and read as a byte array. -/
def stampB : BCodec stampC :=
  BCodec.iso
    (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat
      (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat (BCodec.prod BCodec.bool
        (BCodec.prod (BCodec.option BCodec.nat) (BCodec.list (BCodec.prod BCodec.nat BCodec.nat)))))))))))
    _ _ _

/-- The stamp file reads back as what was written. -/
theorem stampB_roundtrip (s : FootStamp) :
    stampB.decode (stampB.enc s ByteArray.empty) = some s := by
  rw [BCodec.decode_eq]
  have he := stampB.enc_ok s ByteArray.empty
  rw [he]
  simp only [ByteArray.toList_empty, List.nil_append]
  unfold Codec.decode
  rw [show stampC.enc s = stampC.enc s ++ [] from (List.append_nil _).symm, stampC.dec_enc s []]

/-- The covered files, as the daemon checks them: both lengths are still there
and the covered log prefix still hashes the same. `h` is the daemon's hash. -/
def FootStamp.covers (s : FootStamp) (h : ByteArray → Nat) (ob lb : ByteArray) : Bool :=
  0 < s.buckets && s.objLen ≤ ob.size && s.logLen ≤ lb.size &&
    s.logH == h (lb.extract 0 s.logLen) && s.objH == h (ob.extract 0 s.objLen)

/-- **The locator and the index from one pass over the objects file.** Both
`objLocs ob` (the `locs` a boot keeps) and the index are built from the frames'
hashes; computed apart they hash the file twice, which on Cove is 17 s of the
boot each time. -/
def locsIx (ob lb : ByteArray) :
    List (Cli.Hash × Nat × Nat) × List (ChangeId × Nat × Nat) :=
  let locs := objLocs ob
  (locs, ixWithB ob locs ((readRecords Codec.bytes lb.toList).1.getD []))

theorem locsIx_fst (ob lb : ByteArray) : (locsIx ob lb).1 = objLocs ob := rfl

theorem locsIx_snd (ob lb : ByteArray) : (locsIx ob lb).2 = ixL ob lb := ixLB_eq ob lb

/-! ## The covered changes read the same from the grown files

The tables hold the writers of the first `base` changes in store order. The
boot keeps them when the index's first `base` entries are the ones they were
written from (compared against the index file beside them) and each of those
entries points inside the covered objects prefix (checked, not assumed): then
each of those changes decodes to the same object from the grown file, so the
map the tables were written from is the map a rebuild would write now. -/

/-- A span inside the covered prefix decodes to the same change. -/
theorem objAt_prefix (ob : ByteArray) {n j m : Nat} (h : j + m ≤ n) :
    objAt (ob.extract 0 n) j m = objAt ob j m := by
  unfold objAt
  congr 1
  rw [BA.toList_extract, BA.toList_extract, BA.toList_extract, List.drop_take, List.take_take]
  simp only [Nat.sub_zero]
  congr 1
  omega

/-- `find?` that already succeeds in a prefix answers for the whole list. -/
theorem find?_of_take {α} (p : α → Bool) (l : List α) (b : Nat) {x : α}
    (h : (l.take b).find? p = some x) : l.find? p = some x := by
  have hl : l.take b ++ l.drop b = l := List.take_append_drop b l
  calc l.find? p = (l.take b ++ l.drop b).find? p := by rw [hl]
    _ = some x := by rw [List.find?_append, h]; rfl

/-- The order of a prefix of the index. -/
theorem orderD_take (ix : List (ChangeId × Nat × Nat)) (b : Nat) :
    (orderD ix).take b = orderD (ix.take b) := by
  unfold orderD
  rw [List.map_take]

/-- The entry a change in the covered prefix is found at. -/
theorem find?_take_isSome {ix : List (ChangeId × Nat × Nat)} {b : Nat} {i : ChangeId}
    (hi : i ∈ orderD (ix.take b)) : ((ix.take b).find? (·.1 == i)).isSome = true := by
  unfold orderD at hi
  rw [List.mem_map] at hi
  obtain ⟨x, hx, hxi⟩ := hi
  rw [List.isSome_find?, List.any_eq_true]
  exact ⟨x, hx, by simp [hxi]⟩

/-- One `stepG` with two ways of getting the same change. -/
theorem stepG_congr {get get' : ChangeId → Option CObj} {i : ChangeId}
    (h : get i = get' i) (m : Std.HashMap Path (List ChangeId)) :
    stepG get i m = stepG get' i m := by
  unfold stepG
  rw [h]

/-- **A covered change reads the same through the grown index and file.** -/
theorem changeAt_reuse {ob : ByteArray} {ix ix₀ : List (ChangeId × Nat × Nat)} {b n : Nat}
    (hix : ix.take b = ix₀.take b) (hb : ∀ x ∈ ix.take b, x.2.1 + x.2.2 ≤ n)
    {i : ChangeId} (hi : i ∈ orderD (ix.take b)) :
    changeAt ob ix i = changeAt (ob.extract 0 n) ix₀ i := by
  have hs := find?_take_isSome (ix := ix) (b := b) (i := i) hi
  cases hf : (ix.take b).find? (fun x => x.1 == i) with
  | none => rw [hf] at hs; cases hs
  | some x =>
    have hx : x ∈ ix.take b := List.mem_of_find?_eq_some hf
    have h1 : ix.find? (fun x => x.1 == i) = some x := find?_of_take _ _ b hf
    have h2 : ix₀.find? (fun x => x.1 == i) = some x :=
      find?_of_take _ _ b (by rw [← hix]; exact hf)
    unfold changeAt
    rw [h1, h2]
    simp only [Option.bind_some]
    exact (objAt_prefix ob (hb x hx)).symm

/-- `foldr` over a list with two steps that agree on its elements. -/
theorem foldr_congr_mem {α β} {f g : α → β → β} :
    ∀ (l : List α), (∀ a ∈ l, ∀ m, f a m = g a m) → ∀ init, l.foldr f init = l.foldr g init
  | [], _, _ => rfl
  | a :: l, h, init => by
    rw [List.foldr_cons, List.foldr_cons,
      foldr_congr_mem l (fun x hx => h x (List.mem_cons_of_mem _ hx)) init]
    exact h a (List.mem_cons_self ..) _

/-- **The tables' map is the map a rebuild would write now**: the writers of the
first `b` changes are the same read from the covered files and from the grown
ones. -/
theorem baseW_reuse {ob : ByteArray} {ix ix₀ : List (ChangeId × Nat × Nat)} {b n : Nat}
    (hix : ix.take b = ix₀.take b) (hb : ∀ x ∈ ix.take b, x.2.1 + x.2.2 ≤ n) :
    baseW ob ix b = baseW (ob.extract 0 n) ix₀ b := by
  have hord : (orderD ix).take b = (orderD ix₀).take b := by
    rw [orderD_take, orderD_take, hix]
  unfold baseW
  rw [hord, stepG_eq, stepG_eq]
  refine foldr_congr_mem ((orderD ix₀).take b) (fun i hi m => ?_) _
  have hi' : i ∈ orderD (ix.take b) := by
    rw [← orderD_take, hord]
    exact hi
  exact stepG_congr (changeAt_reuse hix hb hi') m

/-! ## What the boot adds: the changes after the base -/

/-- The owners rows of the whole order are the covered ones then the rest's. -/
theorem ownRowsScan_split (get : Nat → Option CObj) (order : List Nat) (b : Nat) :
    (ownRowsScan get order).toList =
      (ownRowsScan get (order.take b)).toList ++ (ownRowsScan get (order.drop b)).toList := by
  unfold ownRowsScan
  simp only []
  have hl : order.take b ++ order.drop b = order := List.take_append_drop b order
  rw [← hl, List.filterMap_append, List.take_append_drop]

/-- The text-order state of the whole order is the rest's on top of the covered
ones' (so a boot carries the stamped state and scans only the rest). -/
theorem monoState_split (get : Nat → Option CObj) (order : List Nat) (b : Nat)
    (s : Bool × Option Nat) :
    monoState get order s = monoState get (order.drop b) (monoState get (order.take b) s) := by
  unfold monoState
  have hl : order.take b ++ order.drop b = order := List.take_append_drop b order
  rw [← hl, List.foldl_append, List.take_append_drop]

/-! ## The certificate the reads need, kept across the boot -/

/-- The tables kept from the stamped boot: the four writer tables, their bucket
count and their base, with the objects, the index and the scan's values fresh. -/
def RdTables.reuse (D : RdTables) (om xm : Mmap) (small : Small)
    (locs : List (Cli.Hash × Nat × Nat)) (owners : Array (Nat × ChangeId)) (mono : Bool) :
    RdTables :=
  { D with objects := om, index := xm, small := small, locs := locs, owners := owners,
           mono := mono }

/-- **Reused tables are written tables.** The stamped boot proved `Written` for
the files it saw; the index's first `base` entries are still those entries and
still point inside the covered objects prefix, so the writers of the first
`base` changes are the same, and the four tables are what a rebuild would write
now. The boot discharges the prefix equality `hpre` by the stamp's length and
hash check, the way the flags table's rows are kept, and `hix`/`hb` by reading
the index file beside the tables. -/
theorem reuse_written {D : RdTables} {ob₀ lb₀ ob lb : ByteArray} {n : Nat}
    {om xm : Mmap} {small : Small} {locs : List (Cli.Hash × Nat × Nat)}
    {owners : Array (Nat × ChangeId)} {mono : Bool}
    (hw : D.Written ob₀ lb₀) (hpre : ob₀ = ob.extract 0 n)
    (hix : (ixL ob lb).take D.base = (ixL ob₀ lb₀).take D.base)
    (hb : ∀ x ∈ (ixL ob lb).take D.base, x.2.1 + x.2.2 ≤ n)
    (hobj : om.model = ob) (hxm : xm.model = encIx (ixL ob lb))
    (hfits : Fits (ixCells (ixL ob lb))) (hlen : (ixCells (ixL ob lb)).length < 256 ^ 8)
    (hsmall : bootScan ob lb = .ok small) (hlocs : locs = objLocs ob)
    (howners : owners.toList = ownRows (listedD ob lb))
    (hmono : mono = ((textIds (listedD ob lb)).foldl monoF (true, none)).1) :
    (D.reuse om xm small locs owners mono).Written ob lb := by
  have hbase : baseW ob (ixL ob lb) D.base = baseW ob₀ (ixL ob₀ lb₀) D.base := by
    have h := baseW_reuse (ix := ixL ob lb) (ix₀ := ixL ob₀ lb₀) (b := D.base) (n := n) (ob := ob)
      hix hb
    rw [← hpre] at h
    exact h
  exact
    { objects := hobj, index := hxm, indexFits := hfits, indexLen := hlen
      small := hsmall, locs := hlocs, owners := howners, mono := hmono
      buckets := hw.buckets
      keyCells := by simp only [RdTables.reuse]; rw [hbase]; exact hw.keyCells
      keyBytes := by simp only [RdTables.reuse]; rw [hbase]; exact hw.keyBytes
      writerIndex := by simp only [RdTables.reuse]; rw [hbase]; exact hw.writerIndex
      writerCells := by simp only [RdTables.reuse]; rw [hbase]; exact hw.writerCells
      keyFits := by simp only [RdTables.reuse]; rw [hbase]; exact hw.keyFits
      writerIndexFits := by simp only [RdTables.reuse]; rw [hbase]; exact hw.writerIndexFits
      writerIndexLen := by simp only [RdTables.reuse]; rw [hbase]; exact hw.writerIndexLen
      writerFits := by simp only [RdTables.reuse]; rw [hbase]; exact hw.writerFits }

#print axioms stampB_roundtrip
#print axioms locsIx_snd
#print axioms changeAt_reuse
#print axioms baseW_reuse
#print axioms ownRowsScan_split
#print axioms monoState_split
#print axioms reuse_written

end Mochi.Disk
