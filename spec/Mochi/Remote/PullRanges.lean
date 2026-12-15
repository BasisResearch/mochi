import Mochi.Remote.PullB
import Mochi.Disk.Mmap
import Mochi.Remote.StatusRefs
import Mochi.Remote.RdStart

/-! The original pull wire as bounded mapped ranges. The runtime iterates
offsets and sends each range before reading the next one. These list-valued
models are used only to prove the concatenation equals the old reply. -/
namespace Mochi.Remote.PullRanges
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Disk
set_option maxHeartbeats 2000000

def chunkSize : Nat := 1048576

def ranges (start count : Nat) : List (Nat × Nat) :=
  if count = 0 then [] else
    let k := min chunkSize count
    (start,k) :: ranges (start+k) (count-k)
termination_by count
decreasing_by simp only [chunkSize] at *; omega

theorem extract_split (data : ByteArray) (start count k : Nat) (hk : k ≤ count) :
    (data.extract start (start+k)).toList ++
      (data.extract (start+k) (start+count)).toList =
      (data.extract start (start+count)).toList := by
  simp only [BA.toList_extract,Nat.add_sub_cancel_left]
  have hs : start+count-(start+k) = count-k := by omega
  rw [hs,← List.drop_drop,← List.take_add]
  rw [Nat.add_sub_of_le hk]

theorem ranges_bytes (data : ByteArray) (start count : Nat) :
    (ranges start count).flatMap (fun p => (data.extract p.1 (p.1+p.2)).toList) =
      (data.extract start (start+count)).toList := by
  rw [ranges]
  split
  · next h => subst count; simp [BA.toList_extract]
  · next h =>
    simp only [List.flatMap_cons]
    rw [ranges_bytes data (start+min chunkSize count) (count-min chunkSize count)]
    have hk : min chunkSize count ≤ count := Nat.min_le_right _ _
    have he : start+min chunkSize count+(count-min chunkSize count) = start+count := by omega
    rw [he]
    exact extract_split data start count _ hk
termination_by count
decreasing_by simp only [chunkSize] at *; omega

def arrayParts (data : ByteArray) (start : Nat) : List ByteArray :=
  (ranges start (data.size-start)).map fun p => data.extract p.1 (p.1+p.2)

theorem arrayParts_bytes (data : ByteArray) (start : Nat) :
    (arrayParts data start).flatMap ByteArray.toList = data.toList.drop start := by
  rw [arrayParts,List.flatMap_map]
  change (ranges start (data.size-start)).flatMap
    (fun p => (data.extract p.1 (p.1+p.2)).toList) = _
  rw [ranges_bytes,BA.toList_extract,Nat.add_sub_cancel_left]
  rw [← BA.length_toList,← List.length_drop,List.take_length]

def mappedParts (m : Mmap) (start : Nat) : List ByteArray :=
  (ranges start (m.size-start)).map fun p => m.slice p.1 p.2

theorem mappedParts_bytes (m : Mmap) (start : Nat) :
    (mappedParts m start).flatMap ByteArray.toList = m.model.toList.drop start := by
  exact arrayParts_bytes m.model start

def objectsParts (m : Mmap) (tail : ByteArray) (n : Nat) : List ByteArray :=
  mappedParts m n ++ arrayParts tail (n-m.size)

theorem objectsParts_bytes (m : Mmap) (tail : ByteArray) (n : Nat) :
    (objectsParts m tail n).flatMap ByteArray.toList =
      (m.model++tail).toList.drop n := by
  simp only [objectsParts,List.flatMap_append,mappedParts_bytes,arrayParts_bytes,
    BA.toList_append,List.drop_append,Mmap.size,BA.length_toList]

def bodySize (objects log : Nat) : Nat :=
  1 + (Codec.encNat 1).length + (Codec.encNat objects).length + objects +
    (Codec.encNat log).length + log

def head (v : UInt8) (objects log : Nat) : ByteArray :=
  PullB.httpHead (bodySize objects log) ++
    BCodec.encNatB objects (BCodec.encNatB 1 (ByteArray.empty.push v))

def logHead (n : Nat) : ByteArray := BCodec.encNatB n ByteArray.empty

def parts (b : Bytes) (m : Mmap) (tail log : ByteArray) (n off : Nat) : List ByteArray :=
  [head (replyVersion b) (m.size+tail.size-n) (log.size-off)] ++
    objectsParts m tail n ++ [logHead (log.size-off)] ++ arrayParts log off

theorem suffix_size (b : ByteArray) (n : Nat) : (PullB.suffix b n).size = b.size-n := by
  rw [← BA.length_toList,PullB.suffix_eq,List.length_drop,BA.length_toList]

theorem parts_eq (b : Bytes) (w : Bool) (m : Mmap) (tail log : ByteArray) (n off : Nat) :
    (parts b m tail log n off).flatMap ByteArray.toList =
      (PullB.render (.proto b w)
        (.store (PullB.suffix (m.model++tail) n) (PullB.suffix log off))).toList := by
  simp only [parts,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    objectsParts_bytes,arrayParts_bytes,head,logHead,BA.toList_append,
    BCodec.encNatB_ok,BA.toList_push,ByteArray.toList_empty]
  simp only [PullB.render,PullB.encodeInto_ok,BA.toList_append,PullB.empty_toList,List.nil_append]
  simp only [PullB.bodySize,PullB.Answer.toResp,respFor,C.resp,Codec.bytes,
    PullB.suffix_eq,suffix_size,ByteArray.size_append,Mmap.size,bodySize]
  simp only [BA.toList_append,List.length_drop,List.length_append,BA.length_toList,
    List.append_assoc,List.cons_append,List.nil_append]

def valid (n : Nat) (h log : Bytes) (objects records : ByteArray) : Bool :=
  PullB.prefixB log records && decide (n ≤ objects.size) &&
    objHashB (PullB.takeBytes objects n) == h

def zeroValid (h log : Bytes) (records : ByteArray) : Bool :=
  PullB.prefixB log records && objHashB ByteArray.empty == h

theorem take_zero (objects : ByteArray) : PullB.takeBytes objects 0 = ByteArray.empty := by
  apply BA.toList_inj
  rw [PullB.takeBytes_eq]
  simp

theorem valid_zero (h log : Bytes) (objects records : ByteArray) :
    valid 0 h log objects records = zeroValid h log records := by
  simp only [valid,zeroValid,take_zero,Nat.zero_le,decide_true,Bool.and_true]

@[noinline] def check (n : Nat) (h log : Bytes) (objects : Thunk ByteArray)
    (records : ByteArray) (_ : Unit) : ByteArray :=
  StatusRefs.encode BCodec.bool
    (if n = 0 then zeroValid h log records else valid n h log objects.get records)

theorem check_eq (n : Nat) (h log : Bytes) (objects : Thunk ByteArray) (records : ByteArray) :
    BCodec.bool.decode (check n h log objects records ()) =
      some (valid n h log objects.get records) := by
  unfold check
  rw [StatusRefs.decode_encode]
  by_cases hn : n = 0
  · subst n; simp only [↓reduceIte,valid_zero]
  · simp only [hn,↓reduceIte]

def refusal : PullB.Answer := .fail
  "the local store has changes the remote does not (it is not a prefix of the remote's); clone again\n"

theorem answer_true (n : Nat) (h log : Bytes) (objects records : ByteArray)
    (hv : valid n h log objects records = true) :
    PullB.answer n h log objects records =
      .store (PullB.suffix objects n) (PullB.suffix records log.length) := by
  unfold PullB.answer
  exact if_pos hv

theorem answer_false (n : Nat) (h log : Bytes) (objects records : ByteArray)
    (hv : valid n h log objects records = false) :
    PullB.answer n h log objects records = refusal := by
  unfold PullB.answer
  rw [show (PullB.prefixB log records && decide (n ≤ objects.size) &&
      objHashB (PullB.takeBytes objects n) == h) = false from hv]
  rfl

theorem reply_eq (b : Bytes) (w : Bool) (m : Mmap) (tail records : ByteArray)
    (n : Nat) (h log : Bytes) (hv : valid n h log (m.model++tail) records = true) :
    (parts b m tail records n log.length).flatMap ByteArray.toList =
      (PullB.render (.proto b w) (PullB.answer n h log (m.model++tail) records)).toList := by
  rw [answer_true _ _ _ _ _ hv]
  exact parts_eq _ _ _ _ _ _ _

/-- The ready snapshot's existing mapping thunk, without copying its prefix. -/
def objects (m : Mmap) : Thunk ByteArray := Thunk.mk fun _ => m.slice 0 m.size

theorem objects_get (m : Mmap) : (objects m).get = m.model := by
  simp only [objects,Thunk.get,Thunk.mk,Mmap.slice,Mmap.size,Nat.zero_add,
    ByteArray.extract_zero_size]

theorem extend_base (F : RdMachine.FOps) (S : RdMachine.SnapF) (batch : Mochi.Crash.Batch) :
    (S.extendBy F batch).o = S.o := rfl

theorem snapshot_bytes (S : RdMachine.SnapF) (m : Mmap) (h : S.o.get = m.model) :
    S.bytes = m.model++S.ot := by
  simp only [RdMachine.SnapF.bytes,h]

#print axioms objects_get
#print axioms extend_base
#print axioms snapshot_bytes

#print axioms ranges_bytes
#print axioms mappedParts_bytes
#print axioms objectsParts_bytes
#print axioms parts_eq
#print axioms valid_zero
#print axioms check_eq
#print axioms answer_true
#print axioms answer_false
#print axioms reply_eq
end Mochi.Remote.PullRanges
