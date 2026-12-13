import MochiMmap.MapHeaderWords
import Lean

/-!
Adapted from buzzsaw's X64Encoding and StaticELFInput, under its MIT license.
Copyright (c) 2026 Kiran Gopinathan. The original files remain read-only.
-/

namespace Mochi.Machine.Mmap.Elf
set_option maxRecDepth 32768
inductive Blocks where
  | leaf (bytes : ByteArray)
  | numeral (word count : Nat)
  | node (left right : Blocks)

def Blocks.size : Blocks → Nat
  | .leaf bytes => bytes.size
  | .numeral _ count => count
  | .node left right => left.size + right.size

def Blocks.byte : Nat → Blocks → Nat → UInt8
  | _, .leaf bytes, i => bytes.get! i
  | _, .numeral word count, i =>
    if i < count then (word / 256^i % 256).toUInt8 else 0
  | 0, .node _ _, _ => 0
  | depth+1, .node left right, i =>
    let half := 256 * 2^depth
    if i < half then left.byte depth i else right.byte depth (i-half)

/-- Shared byte-source readers. Storage/depth and range admission stay with
callers; slices and words read through the same byte accessor. -/
def byteSlice (byte : Nat → UInt8) (offset count : Nat) : List UInt8 :=
  (List.range count).map (fun i => byte (offset+i))

def byteWord (byte : Nat → UInt8) (offset count : Nat) : Nat :=
  ((List.range count).map (fun i => (byte (offset+i)).toNat * 256^i)).sum

/-- Balanced byte storage with an explicit traversal depth. -/
structure Input where
  size : Nat
  depth : Nat
  blocks : Blocks

def Input.byte (b : Input) (i : Nat) : UInt8 := b.blocks.byte b.depth i

def Input.slice (b : Input) (o n : Nat) : List UInt8 :=
  byteSlice b.byte o n

def Input.word (b : Input) (o n : Nat) : Nat :=
  byteWord b.byte o n

/-- No default byte is exposed as a successful read outside the input. -/
def Input.read (b : Input) (i : Nat) : Option UInt8 :=
  if i < b.size then some (b.byte i) else none

def Input.readSlice (b : Input) (o n : Nat) : Option (List UInt8) :=
  if o+n ≤ b.size then some (b.slice o n) else none

theorem read_some (b : Input) (i : Nat) (h : i < b.size) :
    b.read i = some (b.byte i) := by simp [Input.read, h]

theorem read_none (b : Input) (i : Nat) (h : b.size ≤ i) : b.read i = none := by
  simp [Input.read, Nat.not_lt.mpr h]

theorem slice_read (b : Input) (o n i : Nat) (h : o+n ≤ b.size) (hi : i < n) :
    b.read (o+i) = some (b.byte (o+i)) := read_some b _ (by omega)

theorem slice_append (b : Input) (o n m : Nat) :
    b.slice o (n+m) = b.slice o n ++ b.slice (o+n) m := by
  simp [Input.slice, byteSlice, List.range_add, List.map_append, List.map_map, Nat.add_assoc]

/-- Packed shape prevents holes, depth exhaustion, or reads into padded leaves.
The left child is full whenever the right child contains any input. -/
def packed : Nat → Blocks → Bool
  | 0, .leaf bs => bs.size ≤ 256
  | 0, .numeral _ count => count ≤ 256
  | d+1, .node l r => packed d l && packed d r &&
      l.size ≤ 256*2^d && r.size ≤ 256*2^d &&
      (r.size == 0 || l.size == 256*2^d)
  | _, _ => false

/-- A successful traversal ends at a real leaf byte, never get!'s fallback. -/
def stored : Nat → Blocks → Nat → Prop
  | _, .leaf bs, i => i < bs.size
  | _, .numeral _ count, i => i < count
  | 0, .node _ _, _ => False
  | d+1, .node l r, i =>
      if i < 256*2^d then stored d l i else stored d r (i-256*2^d)

theorem packed_stored (d : Nat) (b : Blocks) (h : packed d b = true)
    (i : Nat) (hi : i < b.size) : stored d b i := by
  induction d generalizing b i with
  | zero => cases b <;> simp_all [packed, stored, Blocks.size]
  | succ d ih =>
    cases b with
    | leaf bs => simp [packed] at h
    | numeral word count => simp [packed] at h
    | node l r =>
      simp only [packed, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        beq_iff_eq] at h
      simp only [Blocks.size] at hi
      simp only [stored]
      split
      · apply ih l h.1.1.1.1
        rcases h.2 with hz | hl <;> omega
      · apply ih r h.1.1.1.2
        omega

def Input.Valid (b : Input) : Prop := b.blocks.size = b.size ∧ packed b.depth b.blocks = true

theorem valid_stored (b : Input) (h : b.Valid) (i : Nat) (hi : i < b.size) :
    stored b.depth b.blocks i := packed_stored b.depth b.blocks h.2 i (by simpa only [h.1] using hi)

/-- A little-endian numeral quotes a complete leaf compactly. All byte
extraction remains an ordinary reducible Lean definition. -/
def numeralBytes (word count : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin count => (word / 256^i.val % 256).toUInt8)

theorem numeralBytes_size (word count : Nat) : (numeralBytes word count).size = count := by
  simp [numeralBytes, ByteArray.size]

theorem numeralBytes_get (word count i : Nat) (hi : i < count) :
    (numeralBytes word count)[i]'(by simpa only [numeralBytes_size] using hi) =
      (word / 256^i % 256).toUInt8 := by
  change (Array.ofFn (fun j : Fin count => (word / 256^j.val % 256).toUInt8))[i]'(by simpa using hi) = _
  simp

/-- Compact leaves have exactly the byte-array interpretation used by the
original balanced input, including its zero fallback outside the leaf. -/
theorem numeral_leaf_eq (word count depth i : Nat) :
    Blocks.byte depth (.numeral word count) i =
      Blocks.byte depth (.leaf (numeralBytes word count)) i := by
  by_cases hi : i < count
  · simp only [Blocks.byte, if_pos hi, numeralBytes, ByteArray.get!]
    rw [getElem!_pos (Array.ofFn (fun j : Fin count => (word / 256^j.val % 256).toUInt8))
      i (by simpa using hi)]
    simp
  · simp [Blocks.byte, hi, numeralBytes, ByteArray.get!, getElem!_neg] <;> rfl

/-- Quotes only the actual complete bytes and length. No ELF inspection, proof
construction, truncation or external disassembler is involved. Depth is chosen
only to hold the input in the existing 256-byte balanced representation. -/
elab "elfInput(" path:str ")" : term => do
  let bytes ← IO.FS.readBinFile path.getString
  let mut depth := 0
  while 256 * 2^depth < bytes.size do depth := depth + 1
  let rec tree : Nat → Nat → Lean.Expr
    | 0, start =>
      let leaf := bytes.extract start (min bytes.size (start+256))
      let word := leaf.data.toList.foldr (fun byte rest => byte.toNat + 256*rest) 0
      Lean.mkApp2 (Lean.mkConst ``Blocks.numeral) (Lean.toExpr word) (Lean.toExpr leaf.size)
    | d+1, start => Lean.mkApp2 (Lean.mkConst ``Blocks.node)
        (tree d start) (tree d (start + 256 * 2^d))
  return Lean.mkApp3 (Lean.mkConst ``Input.mk) (Lean.toExpr bytes.size)
    (Lean.toExpr depth) (tree depth 0)

end Mochi.Machine.Mmap.Elf

namespace Mochi.Machine.Mmap.Elf

theorem readSlice_length {b : Input} {o n : Nat} {bytes : List UInt8}
    (h : b.readSlice o n = some bytes) : o+n ≤ b.size ∧ bytes.length = n := by
  unfold Input.readSlice at h
  split at h
  · simp only [Option.some.injEq] at h
    subst bytes
    exact ⟨by assumption, by simp [Input.slice,byteSlice]⟩
  · contradiction

end Mochi.Machine.Mmap.Elf

namespace Mochi.Machine.Mmap.Elf

/-- Every byte admitted by a successful bounded slice reaches actual stored
leaf data. This rules out the balanced input's out-of-range fallback. -/
theorem readSlice_storage {b : Input} (valid : b.Valid) {o n : Nat}
    {bytes : List UInt8} (read : b.readSlice o n = some bytes) :
    ∀ i < n, stored b.depth b.blocks (o+i) := by
  have bound := (readSlice_length read).1
  intro i hi
  exact valid_stored b valid _ (by omega)

end Mochi.Machine.Mmap.Elf
