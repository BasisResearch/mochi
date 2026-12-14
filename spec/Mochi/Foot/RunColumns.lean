import Mochi.Foot.PackedColumns

/-! Checked block runs preserve arbitrary immutable operation columns. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

inductive NatBlock where
  | run (size first step : Nat)
  | dense (values : Array Nat)

def NatBlock.expand : NatBlock → Array Nat
  | .run n first step => (Array.range n).map (fun i => first + step*i)
  | .dense values => values

def NatBlock.read (b : NatBlock) (i : Nat) : Option Nat :=
  match b with
  | .run n first step => if i < n then some (first + step*i) else none
  | .dense values => values[i]?

theorem NatBlock.read_eq (b : NatBlock) (i : Nat) : b.read i = b.expand[i]? := by
  cases b with
  | dense values => rfl
  | run n first step => simp [read,expand,Array.getElem?_range]

def NatBlock.pack (values : Array Nat) : NatBlock :=
  let first := values[0]?.getD 0
  let step := (values[1]?.getD first)-first
  let candidate := NatBlock.run values.size first step
  if candidate.expand == values then candidate else .dense values

theorem NatBlock.expand_pack (values : Array Nat) : (NatBlock.pack values).expand = values := by
  unfold pack
  dsimp only
  split
  · next h => exact eq_of_beq h
  · rfl

theorem NatBlock.read_pack (values : Array Nat) (i : Nat) :
    (NatBlock.pack values).read i = values[i]? := by rw [read_eq,expand_pack]

def columnBlockSize : Nat := 1024

structure RunColumn where
  size : Nat
  blocks : Array NatBlock

def RunColumn.pack (values : Array Nat) : RunColumn :=
  ⟨values.size, Array.ofFn fun i : Fin ((values.size+columnBlockSize-1)/columnBlockSize) =>
    NatBlock.pack (values.extract (i.val*columnBlockSize) ((i.val+1)*columnBlockSize))⟩

@[inline] def RunColumn.read (c : RunColumn) (i : Nat) : Option Nat :=
  if i < c.size then
    (c.blocks[i/columnBlockSize]?).bind (fun b => b.read (i%columnBlockSize))
  else none

theorem RunColumn.read_pack (values : Array Nat) (i : Nat) :
    (RunColumn.pack values).read i = values[i]? := by
  unfold read pack
  dsimp only
  by_cases hi : i < values.size
  · have hb : i/columnBlockSize < (values.size+columnBlockSize-1)/columnBlockSize := by
      simp only [columnBlockSize]
      omega
    simp only [hi,↓reduceIte,Array.getElem?_ofFn,hb,dite_true,Option.bind_some,NatBlock.read_pack]
    rw [Array.getElem?_extract]
    simp only [columnBlockSize] at *
    have hsum : i/1024*1024+i%1024 = i := by omega
    simp [hsum]
    omega
  · simp only [hi,↓reduceIte]
    exact (Array.getElem?_eq_none (show values.size ≤ i by omega)).symm

structure RunColumns where
  a : RunColumn
  b : RunColumn
  stamp : RunColumn

def runColumnsOf (rows : PackedColumns) : RunColumns :=
  ⟨.pack rows.a,.pack rows.b,.pack rows.stamp⟩

@[inline] def runColumnRead (base : Nat) (rows : RunColumns) (x : Nat) : Option COp :=
  match rows.stamp.read x,rows.a.read x,rows.b.read x with
  | some s,some a,some b => unpackColumns base x a b s
  | _,_,_ => none

theorem runColumnRead_of (base : Nat) (rows : PackedColumns) (x : Nat) :
    runColumnRead base (runColumnsOf rows) x = packedColumnRead base rows x := by
  simp only [runColumnRead,runColumnsOf,RunColumn.read_pack,packedColumnRead]
  rfl

@[noinline] def runColumnOp (back : Nat → Option COp) (rows : RunColumns) (x : Nat) : Option COp :=
  (runColumnRead packedBase rows x).or (back x)

theorem runColumnOp_of (back : Nat → Option COp) (rows : PackedColumns) :
    runColumnOp back (runColumnsOf rows) = packedColumnOp back rows := by
  funext x
  rw [runColumnOp,runColumnRead_of]
  rfl

@[noinline] def runColumnStamp (back : Nat → Option COp) (rows : RunColumns) (x : Nat) : Option OpStamp :=
  match rows.stamp.read x with
  | none => (back x).map opStamp
  | some s => if s = 0 then (back x).map opStamp else
      some ⟨(s-1)/packedBase,(s-1)%packedBase⟩

theorem runColumnStamp_of (back : Nat → Option COp) (rows : PackedColumns) :
    runColumnStamp back (runColumnsOf rows) = packedColumnStamp back rows := by
  funext x
  simp only [runColumnStamp,runColumnsOf,RunColumn.read_pack,packedColumnStamp]
  rfl

@[noinline] def compactRunData (D : RdTables) : CompactDiskData :=
  let get := changeAtMS D.objects D.index
  let R := diskReadsFrom D get
  let order := R.storeOrder.toList
  let keys := makeKeys get order
  let dense := makePackedColumns get order R.nextId
  let index := runColumnsOf dense
  let stamp := runColumnStamp R.op index
  let R := {R with op := runColumnOp R.op index}
  ⟨compactHeadTagged R (readKeysCache get keys) stamp,keys,dense.stamp.size⟩

theorem compactRunData_eq (D : RdTables) : compactRunData D = compactColumnData D := by
  simp only [compactRunData,runColumnOp_of,runColumnStamp_of,compactColumnData]

/-- Retain only fields needed for text reads, rather than the full boot record. -/
@[noinline] def mappedTextFields (objects : Mmap) (owners : Array (Nat × ChangeId)) (mono : Bool)
    (tm : Mmap) (fallback : Nat → Option ByteArray) (sorted : Bool) (x : Nat) : Option ByteArray :=
  if mono && sorted then
    match lookupM tm x with
    | some (off,packed) =>
      if ownerOfA owners x == some (packed / textPackBase) then
        some (objects.slice off (packed % textPackBase))
      else fallback x
    | none => fallback x
  else fallback x

theorem mappedTextFields_eq (D : RdTables) (tm : Mmap) (fallback : Nat → Option ByteArray) (sorted : Bool) :
    mappedTextFields D.objects D.owners D.mono tm fallback sorted = mappedTextSorted D tm fallback sorted := rfl

@[noinline] def rawObjectFields (objects : Mmap) (locs : List (Cli.Hash × Nat × Nat))
    (h : Cli.Hash) : Option ByteArray :=
  (locs.find? (·.1 == h)).map fun x => objects.slice x.2.1 x.2.2

theorem rawObjectFields_eq (D : RdTables) : rawObjectFields D.objects D.locs = rawObjectRd D := rfl

@[noinline] def preparedRunData (D : RdTables) (textIndex : Option Mmap) : PreparedCompact :=
  let data := compactRunData D
  let R := data.reads
  let R := match textIndex with
    | none => R
    | some tm => {R with text := mappedTextFields D.objects D.owners D.mono tm R.text (ownerSorted D.owners)}
  ⟨⟨tipRead R,rawObjectFields D.objects D.locs⟩,data.keys,data.opCount⟩

theorem preparedRunData_eq (D : RdTables) (textIndex : Option Mmap) :
    preparedRunData D textIndex = preparedCompactData D textIndex := by
  rw [← preparedColumnsData_eq]
  unfold preparedRunData preparedColumnsData
  rw [compactRunData_eq,rawObjectFields_eq]
  cases textIndex <;> simp only [mappedTextFields_eq]

#print axioms RunColumn.read_pack
#print axioms compactRunData_eq
#print axioms preparedRunData_eq
end Mochi.Foot
