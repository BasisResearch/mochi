import Mochi.Git.Import
import Mochi.Git.Hash.Sha1
import Mochi.Git.Hash.Sha256.Api
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# A verified object store built from untrusted bytes

The I/O shell hands the core the raw output of `git cat-file --batch`.
`ofBatch` parses it and files each object under the hash *it computes*, so
`verified_ofBatch` holds whatever the input was: a wrong, truncated or
malicious stream can only make objects missing, never wrong.
-/

namespace Mochi.Git

/-- git's SHA-1 object ids (`extensions.objectFormat = sha1`). -/
def sha1Fn : HashFn := ⟨20, fun m => (Hash.Sha1.sha1 m).data.toList⟩
/-- git's SHA-256 object ids (`extensions.objectFormat = sha256`). -/
def sha256Fn : HashFn := ⟨32, fun m => (Hash.Sha256.sha256 m).toList⟩

/-- The hash of an `--show-object-format` answer. -/
def HashFn.ofFormat (s : String) : Option HashFn :=
  if s = "sha1" then some sha1Fn else if s = "sha256" then some sha256Fn else none

abbrev Store := Std.HashMap Bytes ByteArray

def Store.fetch (s : Store) (h : Bytes) : Option ByteArray := s[h]?

/-- File an object under its own hash. -/
def Store.add (H : HashFn) (s : Store) (o : ByteArray) : Store := s.insert (H.digest o) o

theorem Store.verified_empty (H : HashFn) : Verified H (Store.fetch ∅) := by
  intro h b hb
  simp [Store.fetch] at hb

theorem Store.verified_add {H : HashFn} {s : Store} (hs : Verified H s.fetch) (o : ByteArray) :
    Verified H (s.add H o).fetch := by
  intro h b hb
  simp only [Store.fetch, Store.add, Std.HashMap.getElem?_insert] at hb
  split at hb
  · rename_i e; cases hb; exact beq_iff_eq.1 e
  · exact hs h b hb

/-! ## `git cat-file --batch` output

Each object is `<hex> <type> <size>\n<content>\n`; an unknown name is
`<name> missing\n`. -/

/-- The first index `≥ i` holding `x`. -/
def findByte (b : ByteArray) (x : UInt8) (i : Nat) : Option Nat :=
  if h : i < b.size then
    if b[i] = x then some i else findByte b x (i + 1)
  else none
termination_by b.size - i

/-- Space-separated words. -/
def words (l : Bytes) : List Bytes :=
  match h : splitOn? 0x20 l with
  | some (w, r) => w :: words r
  | none => [l]
termination_by l.length
decreasing_by exact splitOn?_length h

/-- Parse records from offset `i`, at most `fuel` of them. -/
def batchLoop (H : HashFn) (b : ByteArray) : Nat → Nat → Store → Store
  | 0, _, s => s
  | fuel + 1, i, s =>
    match findByte b 0x0a i with
    | none => s
    | some j =>
      match words (b.extract i j).data.toList with
      | [_, ty, size] =>
        match parseDecimal size with
        | some n =>
          let o := (ty ++ [0x20] ++ size ++ [0]).toByteArray ++ b.extract (j + 1) (j + 1 + n)
          batchLoop H b fuel (j + 2 + n) (s.add H o)
        | none => batchLoop H b fuel (j + 1) s
      | _ => batchLoop H b fuel (j + 1) s

def ofBatch (H : HashFn) (b : ByteArray) : Store := batchLoop H b b.size 0 ∅

theorem verified_batchLoop {H : HashFn} {b : ByteArray} :
    ∀ (fuel i : Nat) (s : Store), Verified H s.fetch → Verified H (batchLoop H b fuel i s).fetch
  | 0, _, _, hs => hs
  | fuel + 1, i, s, hs => by
    unfold batchLoop
    split
    · exact hs
    · split
      · split
        · exact verified_batchLoop fuel _ _ (Store.verified_add hs _)
        · exact verified_batchLoop fuel _ _ hs
      · exact verified_batchLoop fuel _ _ hs

/-- Whatever the shell passed in, the store is verified. -/
theorem verified_ofBatch (H : HashFn) (b : ByteArray) : Verified H (ofBatch H b).fetch :=
  verified_batchLoop _ _ _ (Store.verified_empty H)

def hexString (h : Bytes) : String := String.ofList ((hex h).map fun b => Char.ofNat b.toNat)

/-- A generous bound on directory depth; it only makes `resolve` structural. -/
def maxDepth : Nat := 4096

/-! ## Walking history -/

def Store.commit (H : HashFn) (s : Store) (h : Bytes) : Option Headed :=
  match (s.fetch h).bind (Obj.decode H.len) with
  | some (.commit c) => some c
  | _ => none

/-- Up to `n` commits reachable from `todo` and present in the store, each
once, depth first along first parents. `fuel` bounds the steps. -/
def history (H : HashFn) (s : Store) : Nat → Nat → List Bytes → Std.HashSet Bytes → List Bytes →
    List Bytes
  | 0, _, _, _, acc => acc.reverse
  | _, 0, _, _, acc => acc.reverse
  | _ + 1, _ + 1, [], _, acc => acc.reverse
  | fuel + 1, n + 1, h :: todo, seen, acc =>
    if seen.contains h then history H s fuel (n + 1) todo seen acc
    else match s.commit H h with
      | some c => history H s fuel n (c.parents ++ todo) (seen.insert h) (h :: acc)
      | none => history H s fuel (n + 1) todo (seen.insert h) acc

end Mochi.Git
