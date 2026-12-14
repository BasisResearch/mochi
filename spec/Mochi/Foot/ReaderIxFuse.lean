import Mochi.Foot.ReaderIxSplit

/-!
# C31-G7-ready: the reader's per-change tables, built in one pass

Measured on the Cove copy with the daemon's own clock (kept mapped boot, warm,
busy box), the five per-change tables inside the 18-20 s window between the
reader being constructed and the socket listening cost: `opTableScan` 3.4 s,
`depIndex` 1.7 s, `ancIndexScan` 1.8 s, `makeKeys` 2.9 s,
`makePackedColumns` 3.6 s. A pass over the same store order that decodes every
change with `get` and **builds nothing** costs 1.7 s, and a second such pass
costs 1.8 s: decoding is paid again by every pass. So four of those five tables
are a decode pass plus a little of their own work, and the five are five decodes
of the same 16,894 changes.

That is what this module removes. `fuseTabs` walks the store order once,
decodes each change once, and updates the op table, the ancestor index, the key
cache and the packed op columns from that one decoded object; `fuseTabs_op`,
`fuseTabs_anc`, `fuseTabs_keys` and `fuseTabs_cols` prove each component is
exactly what its own builder produces. (`depIndex` is deliberately left out: it
is keyed by `o.id` over the op table's order, so folding it into a pass over the
store order would need `get i` to return an object whose id is `i`, which is a
property of how the writer lays the file out and not of `changeAtMS`. It keeps
its own pass.)

Using them needs the pipeline to accept tables it builds itself today, so
`diskReadsFromWith`, `compactRunDataWith` and `preparedRunDataWith` take them as
parameters and are proved equal to `diskReadsFrom`, `compactRunData` and
`preparedRunData` whenever the parameters are the canonical builds. Nothing in
`StoreRd`, `DerivedRead`, `DerivedOps`, `CachedStore`, `CompactKeys` or
`PackedColumns` is edited, and no existing statement moves.
-/

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

/-! ## One pass over the changes -/

/-- The four tables a single decode of each change can fill. The op table's two
columns accumulate in reverse, so the step is a cons and `op` reverses once. -/
structure ReaderTabs where
  rowsR : List (Nat × ChangeId)
  idsR : List ChangeId
  anc : Std.HashMap Nat NSet
  keys : Std.HashMap Nat ChangeKeys
  cols : PackedColumns

/-- One change, decoded once, into all four. -/
def fuseStep (get : Nat → Option CObj) (s : ReaderTabs) (i : Nat) : ReaderTabs :=
  match get i with
  | none => s
  | some o =>
    { rowsR := match o.edits.head? with
        | some e => (e.id,o.id) :: s.rowsR
        | none => s.rowsR
      idsR := o.id :: s.idsR
      anc := ancStep s.anc o
      keys := s.keys.insert i (changeKeys o)
      cols := (objOps o).foldl (packedColumnStep packedBase) s.cols }

/-- The whole store order in one pass. `limit` is `makePackedColumns`'s own
bound on the column length. -/
def fuseTabs (get : Nat → Option CObj) (order : List Nat) (limit : Nat) : ReaderTabs :=
  let n := min (8*1024*1024) limit
  order.foldl (fuseStep get)
    { rowsR := [], idsR := [], anc := {}, keys := {},
      cols := ⟨Array.replicate n 0,Array.replicate n 0,Array.replicate n 0⟩ }

/-- The op table the pass filled. -/
def ReaderTabs.op (s : ReaderTabs) : OpTable := ⟨s.rowsR.reverse.toArray,s.idsR.reverse,{}⟩

/-- The key cache the pass filled. -/
def ReaderTabs.keyCache (s : ReaderTabs) : KeyCache := ⟨s.keys⟩

/-- **The pass is the four builders**, from any starting tables: each component
is what that builder's own fold produces from the matching starting value. The
op columns accumulate reversed, which is where the `reverse` in `op` comes
from. -/
theorem fuseStep_fold (get : Nat → Option CObj) : ∀ (xs : List Nat) (s : ReaderTabs),
    xs.foldl (fuseStep get) s =
      { rowsR := (xs.filterMap fun i =>
            (get i).bind fun o => o.edits.head?.map fun e => (e.id,o.id)).reverse ++ s.rowsR
        idsR := (xs.filterMap fun i => (get i).map (·.id)).reverse ++ s.idsR
        anc := xs.foldl (ancScanStep get) s.anc
        keys := xs.foldl (buildStep fun i => (get i).map changeKeys) s.keys
        cols := xs.foldl (packedColumnsStep get) s.cols } := by
  intro xs
  induction xs with
  | nil => intro s; rfl
  | cons i xs ih =>
    intro s
    rw [List.foldl_cons,ih]
    cases h : get i with
    | none =>
      simp [fuseStep,ancScanStep,buildStep,packedColumnsStep,h]
    | some o =>
      cases he : o.edits.head? with
      | none =>
        simp [fuseStep,ancScanStep,buildStep,packedColumnsStep,h,he]
      | some e =>
        simp [fuseStep,ancScanStep,buildStep,packedColumnsStep,h,he]

/-- **The pass's op table is `opTableScan`.** -/
theorem fuseTabs_op (get : Nat → Option CObj) (order : List Nat) (limit : Nat) :
    (fuseTabs get order limit).op = opTableScan get order := by
  unfold fuseTabs ReaderTabs.op opTableScan
  rw [fuseStep_fold]
  simp only [List.append_nil,List.reverse_reverse]

/-- **The pass's ancestor index is `ancIndexScan`.** -/
theorem fuseTabs_anc (get : Nat → Option CObj) (order : List Nat) (limit : Nat) :
    (fuseTabs get order limit).anc = ancIndexScan get order := by
  unfold fuseTabs ancIndexScan
  rw [fuseStep_fold]
  unfold ancScanStep
  rfl

/-- **The pass's key cache is `makeKeys`.** -/
theorem fuseTabs_keys (get : Nat → Option CObj) (order : List Nat) (limit : Nat) :
    (fuseTabs get order limit).keyCache = makeKeys get order := by
  unfold fuseTabs ReaderTabs.keyCache makeKeys
  rw [fuseStep_fold]
  have h := buildMap_split (fun i => (get i).map changeKeys) [] order
  rw [List.nil_append] at h
  rw [h]
  rfl

/-- **The pass's packed op columns are `makePackedColumns`.** -/
theorem fuseTabs_cols (get : Nat → Option CObj) (order : List Nat) (limit : Nat) :
    (fuseTabs get order limit).cols = makePackedColumns get order limit := by
  unfold fuseTabs makePackedColumns
  rw [fuseStep_fold]
  unfold packedColumnsStep
  rfl

/-! ## The pipeline, with those tables given -/

/-- `diskReadsFrom` with the op table, the ancestor index and the dependency
index handed in. The body is `CachedStore`'s, with those three as parameters. -/
@[noinline] def diskReadsFromWith (D : RdTables) (get : Nat → Option CObj) (O : OpTable)
    (A : Std.HashMap Nat NSet) (deps : Std.HashMap ChangeId (List Nat)) : Rd :=
  let order := D.small.storeOrder.toList
  let writers := writersLsm D.keyCells D.keyBytes D.writerIndex D.writerCells
    D.objects D.index (order.drop D.base)
  let hashes := hashSet D.locs
  let base := D.small.toRd {
    obj := get, hasObj := hashes.contains, writers, head := FRC.empty
    snap := snapRd get writers D.small.main O A deps
    op := opRd get O, anc := ancRd get writers A
    text := textRead get order D.owners D.mono (ownerSorted D.owners) }
  let base := {base with log := shareLog hashes base.log}
  {base with head := headFast base}

/-- **The reader is the same when the three tables are the canonical ones.** -/
theorem diskReadsFromWith_eq (D : RdTables) (get : Nat → Option CObj) {O : OpTable}
    {A : Std.HashMap Nat NSet} {deps : Std.HashMap ChangeId (List Nat)}
    (hO : O = opTableScan get D.small.storeOrder.toList)
    (hA : A = ancIndexScan get D.small.storeOrder.toList)
    (hd : deps = depIndex get O.order) :
    diskReadsFromWith D get O A deps = diskReadsFrom D get := by
  subst hO; subst hA; subst hd; rfl

/-- The reader's store order and next id are the scan's, so a caller can build
the key cache and the op columns before the reader exists. -/
theorem diskReadsFrom_storeOrder (D : RdTables) (get : Nat → Option CObj) :
    (diskReadsFrom D get).storeOrder = D.small.storeOrder := rfl

theorem diskReadsFrom_nextId (D : RdTables) (get : Nat → Option CObj) :
    (diskReadsFrom D get).nextId = D.small.nextId := rfl

/-- `compactRunData` with all five tables handed in. -/
@[noinline] def compactRunDataWith (D : RdTables) (O : OpTable) (A : Std.HashMap Nat NSet)
    (deps : Std.HashMap ChangeId (List Nat)) (keys : KeyCache) (dense : PackedColumns) :
    CompactDiskData :=
  let get := changeAtMS D.objects D.index
  let R := diskReadsFromWith D get O A deps
  let index := runColumnsOf dense
  let stamp := runColumnStamp R.op index
  let R := {R with op := runColumnOp R.op index}
  ⟨compactHeadTagged R (readKeysCache get keys) stamp,keys,dense.stamp.size⟩

/-- **The compact reader record is the same when the five tables are the
canonical ones.** -/
theorem compactRunDataWith_eq (D : RdTables) {O : OpTable} {A : Std.HashMap Nat NSet}
    {deps : Std.HashMap ChangeId (List Nat)} {keys : KeyCache} {dense : PackedColumns}
    (hO : O = opTableScan (changeAtMS D.objects D.index) D.small.storeOrder.toList)
    (hA : A = ancIndexScan (changeAtMS D.objects D.index) D.small.storeOrder.toList)
    (hd : deps = depIndex (changeAtMS D.objects D.index) O.order)
    (hk : keys = makeKeys (changeAtMS D.objects D.index) D.small.storeOrder.toList)
    (hn : dense = makePackedColumns (changeAtMS D.objects D.index) D.small.storeOrder.toList
      D.small.nextId) :
    compactRunDataWith D O A deps keys dense = compactRunData D := by
  unfold compactRunDataWith compactRunData
  simp only [diskReadsFromWith_eq D _ hO hA hd,diskReadsFrom_storeOrder,diskReadsFrom_nextId,hk,hn]

/-- `preparedRunData` with all five tables handed in. -/
@[noinline] def preparedRunDataWith (D : RdTables) (textIndex : Option Mmap) (O : OpTable)
    (A : Std.HashMap Nat NSet) (deps : Std.HashMap ChangeId (List Nat)) (keys : KeyCache)
    (dense : PackedColumns) : PreparedCompact :=
  let data := compactRunDataWith D O A deps keys dense
  let R := data.reads
  let R := match textIndex with
    | none => R
    | some tm => {R with
        text := mappedTextFields D.objects D.owners D.mono tm R.text (ownerSorted D.owners)}
  ⟨⟨tipRead R,rawObjectFields D.objects D.locs⟩,data.keys,data.opCount⟩

/-- **The prepared reader is the same when the five tables are the canonical
ones**, so a boot that fills them in one pass answers exactly as a boot that
builds each of them separately. -/
theorem preparedRunDataWith_eq (D : RdTables) (textIndex : Option Mmap) {O : OpTable}
    {A : Std.HashMap Nat NSet} {deps : Std.HashMap ChangeId (List Nat)} {keys : KeyCache}
    {dense : PackedColumns}
    (hO : O = opTableScan (changeAtMS D.objects D.index) D.small.storeOrder.toList)
    (hA : A = ancIndexScan (changeAtMS D.objects D.index) D.small.storeOrder.toList)
    (hd : deps = depIndex (changeAtMS D.objects D.index) O.order)
    (hk : keys = makeKeys (changeAtMS D.objects D.index) D.small.storeOrder.toList)
    (hn : dense = makePackedColumns (changeAtMS D.objects D.index) D.small.storeOrder.toList
      D.small.nextId) :
    preparedRunDataWith D textIndex O A deps keys dense = preparedRunData D textIndex := by
  unfold preparedRunDataWith preparedRunData
  rw [compactRunDataWith_eq D hO hA hd hk hn]
  rfl

#print axioms fuseStep_fold
#print axioms fuseTabs_op
#print axioms fuseTabs_anc
#print axioms fuseTabs_keys
#print axioms fuseTabs_cols
#print axioms diskReadsFrom_storeOrder
#print axioms diskReadsFrom_nextId
#print axioms diskReadsFromWith_eq
#print axioms compactRunDataWith_eq
#print axioms preparedRunDataWith_eq

end Mochi.Foot
