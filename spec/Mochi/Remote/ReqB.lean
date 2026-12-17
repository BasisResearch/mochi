import Mochi.Remote.Wire

/-!
# The agent request from byte arrays (C31-G5)

The client used to read a workspace as `List UInt8` per file (`Input`) and encode the
request as a `List UInt8` too: on Cove (1,271 files, 34 MB) that peaked at 2.2 GB, about
64 bytes per byte. `InputB` holds the same inputs as `ByteArray`s and `encodeAgentB`
writes the request into one `ByteArray` sized up front.

`encodeAgentB_eq`: the bytes are exactly `encodeReq (.agent cmd inp)` for the `Input`
the byte arrays stand for (`InputB.toInput`), so the server sees the same request it
saw before; nothing on the wire or in the daemon changes.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Agent

/-- A byte array's bytes as the spec's `Bytes`. -/
def bl (b : ByteArray) : Bytes := b.data.toList

/-- The agent command's inputs as the client reads them: `Input` with byte arrays. -/
structure InputB where
  files : List (List String × ByteArray) := []
  base : ByteArray := .empty
  reads : ByteArray := .empty
  pinned : ByteArray := .empty
  /-- The walk's file modes (C27-R-modes-land); `none` when it did not report them. -/
  modes : Option (List (List String × Tree.Kind)) := none
  facts : ByteArray := .empty
  wsFacts : ByteArray := .empty
  mark : String := ""
  imports : ByteArray := .empty
  now : Nat := 0

/-- The `Input` an `InputB` stands for. -/
def InputB.toInput (i : InputB) : Input :=
  { files := i.files.map fun f => (f.1, bl f.2), base := bl i.base, reads := bl i.reads,
    pinned := bl i.pinned, modes := i.modes, facts := bl i.facts, wsFacts := bl i.wsFacts,
    mark := i.mark,
    imports := bl i.imports, now := i.now }

namespace B

/-- `Codec.bytes`: the length, then the bytes. -/
def bytes (acc b : ByteArray) : ByteArray := acc ++ (Codec.encNat b.size).toByteArray ++ b

/-- `C.file`: the path, then the bytes. -/
def file (acc : ByteArray) (f : List String × ByteArray) : ByteArray :=
  bytes (acc ++ (C.path.enc f.1).toByteArray) f.2

/-- `Codec.list C.file`: the count, then each file. -/
def files (acc : ByteArray) (fs : List (List String × ByteArray)) : ByteArray :=
  fs.foldl file (acc ++ (Codec.encNat fs.length).toByteArray)

/-- A bound on the request's size, so the appends below fill one buffer in place. -/
def capacity (i : InputB) : Nat :=
  64 + i.mark.length * 4 + i.files.foldl (fun n f => n + 16 + f.2.size + f.1.foldl (fun m c => m + 8 + c.length * 4) 0) 0 +
    i.base.size + i.reads.size + i.pinned.size + i.facts.size + i.wsFacts.size + i.imports.size

end B

/-- The agent request `encodeReq (.agent cmd inp)`, written into a byte array. -/
def encodeAgentB (cmd : ACmd) (i : InputB) : ByteArray :=
  let acc := ByteArray.emptyWithCapacity (B.capacity i + 4 * (C.acmd.enc cmd).length) ++
    (version :: (Codec.encNat 0 ++ C.acmd.enc cmd)).toByteArray
  let acc := B.files acc i.files
  let acc := B.bytes acc i.base
  let acc := B.bytes acc i.reads
  let acc := B.bytes acc i.pinned
  let acc := acc ++ ((Codec.option (Codec.list C.modeEntry)).enc i.modes).toByteArray
  let acc := B.bytes acc i.facts
  let acc := B.bytes acc i.wsFacts
  let acc := acc ++ (Codec.string.enc i.mark).toByteArray
  let acc := B.bytes acc i.imports
  acc ++ (Codec.nat.enc i.now).toByteArray

/-! ## Proof -/

theorem bl_size (b : ByteArray) : (bl b).length = b.size := Array.length_toList

theorem bl_append (x y : ByteArray) : bl (x ++ y) = bl x ++ bl y := by
  simp [bl, ByteArray.data_append]

theorem bl_toByteArray (l : Bytes) : bl l.toByteArray = l := by
  simp [bl, List.data_toByteArray]

theorem bl_empty (n : Nat) : bl (ByteArray.emptyWithCapacity n) = [] := rfl

theorem bytes_bl (acc b : ByteArray) : bl (B.bytes acc b) = bl acc ++ Codec.bytes.enc (bl b) := by
  simp only [B.bytes, bl_append, bl_toByteArray, Codec.bytes, bl_size, List.append_assoc]

theorem file_bl (acc : ByteArray) (f : List String × ByteArray) :
    bl (B.file acc f) = bl acc ++ C.file.enc (f.1, bl f.2) := by
  simp only [B.file, bytes_bl, bl_append, bl_toByteArray, C.file, Codec.prod, List.append_assoc]

theorem foldl_file_bl (fs : List (List String × ByteArray)) (acc : ByteArray) :
    bl (fs.foldl B.file acc) = bl acc ++ fs.flatMap fun f => C.file.enc (f.1, bl f.2) := by
  induction fs generalizing acc with
  | nil => simp
  | cons f fs ih => simp only [List.foldl, ih, file_bl, List.flatMap_cons, List.append_assoc]

theorem files_bl (acc : ByteArray) (fs : List (List String × ByteArray)) :
    bl (B.files acc fs) = bl acc ++ (Codec.list C.file).enc (fs.map fun f => (f.1, bl f.2)) := by
  simp only [B.files, foldl_file_bl, bl_append, bl_toByteArray, Codec.list, List.flatMap_map,
    List.length_map, List.append_assoc]

/-- The request's bytes, as the spec's `Bytes`. -/
theorem encodeAgentB_bl (cmd : ACmd) (i : InputB) :
    bl (encodeAgentB cmd i) = encodeReq (.agent cmd i.toInput) := by
  simp only [encodeAgentB, bl_append, bytes_bl, files_bl, bl_toByteArray, bl_empty, List.nil_append]
  simp [encodeReq, C.req, C.input, InputB.toInput, List.append_assoc]

/-- **The byte-array request is the request.** -/
theorem encodeAgentB_eq (cmd : ACmd) (i : InputB) :
    encodeAgentB cmd i = (encodeReq (.agent cmd i.toInput)).toByteArray := by
  apply ByteArray.ext
  rw [← encodeAgentB_bl, List.data_toByteArray]
  simp [bl]

end Mochi.Remote
