import Mochi.Foot.ReaderIxFuse
import Mochi.Foot.KeyPrefix
import Std.Data.TreeMap.AdditionalOperations
import Std.Data.HashMap.AdditionalOperations

namespace Mochi.Foot.PackedKeys
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
set_option maxHeartbeats 2000000

abbrev Run := Nat × Nat

def range (start n : Nat) : List Nat := List.range' start n

def expand (rs : List Run) : List Nat := rs.flatMap fun (s,n) => range s n

def push (x : Nat) : List Run → List Run
  | [] => [(x,1)]
  | (s,n)::rs => if x+1 == s then (x,n+1)::rs else (x,1)::(s,n)::rs

theorem expand_push (x : Nat) (rs : List Run) : expand (push x rs) = x :: expand rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    rcases r with ⟨s,n⟩
    by_cases h : x+1 = s
    · simp [push,expand,range,List.range'_succ,h]
    · simp [push,expand,range,List.range'_succ,h]

def pack (xs : List Nat) : List Run := xs.foldr push []

theorem expand_pack (xs : List Nat) : expand (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [pack,List.foldr_cons,expand_push] using congrArg (x :: ·) ih

private theorem impl_roundtrip
    (t : Std.DTreeMap.Internal.Impl Path (fun _ => List Nat)) :
    Std.DTreeMap.Internal.Impl.map (fun _ xs => expand xs)
      (Std.DTreeMap.Internal.Impl.map (fun _ xs => pack xs) t) = t := by
  induction t with
  | leaf => rfl
  | inner sz k v l r hl hr =>
    simp only [Std.DTreeMap.Internal.Impl.map,expand_pack,hl,hr]

theorem tree_roundtrip (t : Std.TreeMap Path (List Nat) compare) :
    (t.map (fun _ xs => pack xs)).map (fun _ xs => expand xs) = t := by
  cases t with
  | mk t =>
    cases t with
    | mk t ht =>
      simp only [Std.TreeMap.map,Std.DTreeMap.map]
      congr 2
      exact impl_roundtrip t

structure Packed where
  id : Nat
  deps : List Nat
  tree : List CEdit
  lines : Std.TreeMap Path (List Run) compare
  info : Meta
  writes : List (Path × Nat)

def encode (k : ChangeKeys) : Packed :=
  ⟨k.id,k.deps,k.tree,k.lines.map (fun _ xs => pack xs),k.info,k.writes⟩

def decode (p : Packed) : ChangeKeys :=
  ⟨p.id,p.deps,p.tree,p.lines.map (fun _ xs => expand xs),p.info,p.writes⟩

theorem decode_encode (k : ChangeKeys) : decode (encode k) = k := by
  cases k
  simp only [encode,decode,tree_roundtrip]

theorem get_roundtrip (m : Std.HashMap Nat ChangeKeys) (i : Nat) :
    ((m.map (fun _ k => encode k)).map (fun _ p => decode p))[i]? = m[i]? := by
  simp only [Std.HashMap.getElem?_map,Option.map_map]
  cases m[i]? <;> simp [Function.comp_def,decode_encode]

/-- The memoized full value is coupled to its compact data by a kernel proof.
Only the selected path is expanded by a parent line read. A child that needs
all keys forces the original full-cache interface once in its own memory. -/
structure Cell where
  payload : Packed
  value : Thunk ChangeKeys
  value_eq : value.get = decode payload

@[noinline] def ofPacked (p : Packed) : Cell :=
  ⟨p,Thunk.mk (fun _ => decode p),rfl⟩

def cell (k : ChangeKeys) : Cell := ofPacked (encode k)

theorem cell_get (k : ChangeKeys) : (cell k).value.get = k := decode_encode k

abbrev Cells := Std.HashMap Nat Cell

def cells (cache : KeyCache) : Cells := cache.entries.map (fun _ k => cell k)

def cache (c : Cells) : KeyCache := ⟨c.map (fun _ x => x.value.get)⟩

theorem cache_lookup (k : KeyCache) (i : Nat) :
    (cache (cells k)).entries[i]? = k.entries[i]? := by
  simp only [cache,cells,Std.HashMap.getElem?_map,Option.map_map]
  cases k.entries[i]? <;> simp [Function.comp_def,cell_get]

theorem cache_valid {k : KeyCache} {R : Rd} (h : k.Valid R) :
    (cache (cells k)).Valid R := by
  intro i m hm
  rw [cache_lookup] at hm
  exact h i m hm

def read (get : Nat → Option CObj) (c : Cells) (i : Nat) : Option ChangeKeys :=
  (c[i]?.map (fun x => x.value.get)).or ((get i).map changeKeys)

theorem read_cache (get : Nat → Option CObj) (c : Cells) :
    read get c = readKeysCache get (cache c) := by
  funext i
  simp only [read,readKeysCache,cache,Std.HashMap.getElem?_map]

theorem read_cells (get : Nat → Option CObj) (k : KeyCache) :
    read get (cells k) = readKeysCache get k := by
  funext i
  simp only [read,cells,Std.HashMap.getElem?_map,Option.map_map]
  cases hm : k.entries[i]? <;> simp [hm,Function.comp_def,cell_get,readKeysCache]

def treeCell (p : Packed) : CObj :=
  {(default : CObj) with id := p.id,deps := p.deps,edits := p.tree}

def tree (get : Nat → Option CObj) (c : Cells) (i : Nat) : Option CObj :=
  (c[i]?.map (fun x => treeCell x.payload)).or ((get i).map treeObj)

theorem tree_eq (get : Nat → Option CObj) (c : Cells) (i : Nat) :
    tree get c i = (read get c i).map ChangeKeys.treeObj := by
  cases hc : c[i]? with
  | none =>
    simp only [tree,read,hc,Option.map_none,Option.none_or]
    cases ho : get i <;> rfl
  | some x =>
    simp only [tree,read,hc,Option.map_some,Option.some_or,Option.map_some,x.value_eq]
    rfl

def lids (get : Nat → Option CObj) (c : Cells) (i : Nat) : Path → List Nat
  | [] => []
  | k::ks => match c[i]? with
    | some x => expand (x.payload.lines.getD (k::ks) [])
    | none => keyLineIds (fun n => (get n).map changeKeys) i (k::ks)

theorem decode_lines (p : Packed) (path : Path) :
    (decode p).lines.getD path [] = expand (p.lines.getD path []) := by
  change (p.lines.map (fun _ xs => expand xs)).getD path [] = expand (p.lines.getD path [])
  rw [Std.TreeMap.getD_map,Std.TreeMap.getD_eq_getD_getElem?]
  cases p.lines[path]? <;> rfl

theorem lids_eq (get : Nat → Option CObj) (c : Cells) (i : Nat) (p : Path) :
    lids get c i p = keyLineIds (read get c) i p := by
  cases p with
  | nil => rfl
  | cons k ks =>
    cases hc : c[i]? with
    | none =>
      simp only [lids,keyLineIds,read,hc,Option.map_none,Option.none_or]
    | some x =>
      simp only [lids,keyLineIds,read,hc,Option.map_some,Option.some_or,Option.map_some,Option.getD_some,x.value_eq]
      exact (decode_lines x.payload (k::ks)).symm

def ids (R : Rd) (get : Nat → Option CObj) (c : Cells) (p : Path) : List Nat :=
  let writers := Std.HashSet.ofList (R.writers p)
  R.main.toList.flatMap fun i => if writers.contains i then lids get c i p else []

theorem ids_eq (R : Rd) (get : Nat → Option CObj) (c : Cells) (p : Path) :
    ids R get c p = compactIds R (read get c) p := by
  simp only [ids,compactIds,lids_eq]

def lines (R : Rd) (get : Nat → Option CObj) (c : Cells)
    (tags : Nat → Option OpStamp) (p : Path) : FL :=
  let work := (ids R get c p).filterMap fun i => (R.op i).map (makeWork tags i)
  applyWork tags R.anc work

theorem lines_eq (R : Rd) (get : Nat → Option CObj) (c : Cells)
    (tags : Nat → Option OpStamp) (p : Path) :
    lines R get c tags p = compactLinesTagged R (read get c) tags p := by
  simp only [lines,compactLinesTagged,ids_eq]

@[noinline] def head (R : Rd) (get : Nat → Option CObj) (c : Cells)
    (tags : Nat → Option OpStamp) : Rd :=
  let treeR := {R with obj := tree get c}
  let root : Thunk FRC := Thunk.mk fun _ => headSelected treeR []
  {R with head := fun p => match p with
    | [] => root.get
    | _::_ => .lines (lines R get c tags p)}

theorem head_eq (R : Rd) (get : Nat → Option CObj) (c : Cells)
    (tags : Nat → Option OpStamp) :
    head R get c tags = compactHeadTagged R (read get c) tags := by
  have ht : tree get c = fun i => (read get c i).map ChangeKeys.treeObj := funext (tree_eq get c)
  simp only [head,compactHeadTagged,ht,lines_eq]
  rfl

structure Prepared where
  store : StoreRd
  keys : Thunk KeyCache
  opCount : Nat

@[noinline] def prepare (D : RdTables) (textIndex : Option Mmap) (O : OpTable)
    (A : Std.HashMap Nat NSet) (deps : Std.HashMap ChangeId (List Nat))
    (c : Cells) (dense : PackedColumns) : Prepared :=
  let get := changeAtMS D.objects D.index
  let base := diskReadsFromWith D get O A deps
  let index := runColumnsOf dense
  let stamp := runColumnStamp base.op index
  let base := {base with op := runColumnOp base.op index}
  let R := head base get c stamp
  let R := match textIndex with
    | none => R
    | some tm => {R with text := mappedTextFields D.objects D.owners D.mono tm R.text (ownerSorted D.owners)}
  ⟨⟨tipRead R,rawObjectFields D.objects D.locs⟩,Thunk.mk (fun _ => cache c),dense.stamp.size⟩

theorem prepare_store_eq (D : RdTables) (textIndex : Option Mmap) (O : OpTable)
    (A : Std.HashMap Nat NSet) (deps : Std.HashMap ChangeId (List Nat))
    (k : KeyCache) (dense : PackedColumns) :
    (prepare D textIndex O A deps (cells k) dense).store =
      (preparedRunDataWith D textIndex O A deps k dense).store := by
  unfold prepare preparedRunDataWith compactRunDataWith
  simp only [head_eq,read_cells]
  cases textIndex <;> rfl

theorem prepare_cache_valid (D : RdTables) (textIndex : Option Mmap) (O : OpTable)
    (A : Std.HashMap Nat NSet) (deps : Std.HashMap ChangeId (List Nat))
    (k : KeyCache) (dense : PackedColumns) (R : Rd) (hk : k.Valid R) :
    (prepare D textIndex O A deps (cells k) dense).keys.get.Valid R :=
  cache_valid hk

#print axioms expand_push
#print axioms expand_pack
#print axioms tree_roundtrip
#print axioms decode_encode
#print axioms get_roundtrip
#print axioms cell_get
#print axioms cache_lookup
#print axioms cache_valid
#print axioms read_cache
#print axioms read_cells
#print axioms tree_eq
#print axioms decode_lines
#print axioms lids_eq
#print axioms ids_eq
#print axioms lines_eq
#print axioms head_eq
#print axioms prepare_store_eq
#print axioms prepare_cache_valid
end Mochi.Foot.PackedKeys
