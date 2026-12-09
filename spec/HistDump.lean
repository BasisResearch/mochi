import Mochi.Impl.Fast.Store
import Mochi.Impl.BCodec

/-!
# `histdump`: a Mochi store's history, regrouped for the compression benchmark (C28)

`histdump OBJECTS OUTDIR` reads a store's `.mochi/objects` (frames of compact change
objects, `Fast.cobjC`, in store order) and writes the same information in two layouts, so that `vendor/zipbench` and `tools/history_layouts.py`
can compare compressing them (docs/history-compression.md):

- `order.bin`: every change object's encoding (`cobjC.enc`), each preceded by its
  length (`encNat`), in store order: the objects file without frame checksums.
- `rest.bin` + `byfile.bin`: the same change objects with their line texts taken out
  (`cobjC.enc` with `texts := []`, length-prefixed, store order), and the texts grouped by
  the file they were inserted into: each file's inserted lines, in the order they were
  inserted, each line followed by a newline. So a file's whole history sits together.
- `files.tsv`: per file key, its offset and length in `byfile.bin` and its number of lines.
- `orphan.bin`: texts no line insertion names (expected empty).

It only reads; nothing here is used by Mochi itself. Frames are split by their length
prefix; checksums are not checked (the store is read by `mochi` itself elsewhere).
-/

open Mochi Mochi.Impl Mochi.Impl.Fast

namespace HistDump

def toBA (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- The payload ranges `(start, length)` of the frames of an objects file, in order; stops
at the first frame that does not fit. -/
partial def frames (a : ByteArray) (i : Nat) (acc : Array (Nat × Nat)) : Array (Nat × Nat) :=
  match BCodec.decNatB a i with
  | none => acc
  | some (n, j) => if j + n + 8 ≤ a.size then frames a (j + n + 8) (acc.push (j, n)) else acc

def keyText (p : Path) : String := "/".intercalate p

def lenPrefixed (b : List UInt8) : ByteArray := toBA (Codec.encNat b.length ++ b)

def main (args : List String) : IO UInt32 := do
  let [objs, out] := args | IO.eprintln "usage: histdump OBJECTS OUTDIR"; return 2
  let a ← IO.FS.readBinFile objs
  let fs := frames a 0 #[]
  IO.FS.createDirAll out
  let mut order : ByteArray := .empty
  let mut rest : ByteArray := .empty
  let mut orphan : ByteArray := .empty
  let mut keys : Array String := #[]
  -- each file's lines, by the file's index in `keys` (pushed in place: no copying)
  let mut keyIdx : Std.HashMap String Nat := {}
  let mut groups : Array (Array ByteArray) := #[]
  let mut bad := 0
  let mut nTexts := 0
  for (j, n) in fs do
    let b := (a.extract j (j + n)).toList
    match cobjC.decode b with
    | none => bad := bad + 1
    | some o =>
      order := order ++ lenPrefixed b
      rest := rest ++ lenPrefixed (cobjC.enc { o with texts := [] })
      -- the file each inserted line belongs to: the key of the line edit with its id
      let mut owner : Std.HashMap Nat String := {}
      for e in o.edits do
        match e with
        | .line k ks i (.ins _ _) => owner := owner.insert i (keyText (k :: ks))
        | _ => pure ()
      for (x, t) in o.texts do
        nTexts := nTexts + 1
        match owner[x]? with
        | some k =>
          let i ← match keyIdx[k]? with
            | some i => pure i
            | none => do
              keyIdx := keyIdx.insert k keys.size
              keys := keys.push k; groups := groups.push #[]
              pure (keys.size - 1)
          groups := groups.modify i (·.push (t ++ toBA [10]))
        | none => orphan := orphan ++ lenPrefixed t.toList
  let mut byfile : ByteArray := .empty
  let mut tsv := "key\toffset\tbytes\tlines\n"
  for (k, ls) in keys.zip groups do
    let off := byfile.size
    for l in ls do byfile := byfile ++ l
    tsv := tsv ++ s!"{k}\t{off}\t{byfile.size - off}\t{ls.size}\n"
  IO.FS.writeBinFile (out ++ "/order.bin") order
  IO.FS.writeBinFile (out ++ "/rest.bin") rest
  IO.FS.writeBinFile (out ++ "/byfile.bin") byfile
  IO.FS.writeBinFile (out ++ "/orphan.bin") orphan
  IO.FS.writeFile (out ++ "/files.tsv") tsv
  IO.println s!"histdump: {fs.size} frames ({bad} undecodable), {a.size} bytes; {nTexts} texts in {keys.size} files: byfile {byfile.size} bytes, rest {rest.size}, orphan {orphan.size}, order {order.size}"
  return (if bad == 0 then 0 else 1)

end HistDump

def main (args : List String) : IO UInt32 := HistDump.main args
