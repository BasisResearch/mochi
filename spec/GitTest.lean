import Mochi.Git.Store

/-!
# Differential tests for the git layer

Run by `tools/git_codec_check.py`, which makes the inputs with git itself
and Python's `hashlib`:

* `gittest sha FILE`: lines `<hex message> <sha1> <sha256>`; checks the
  executable hashes (and hence, by `Fast.sha*_eq`, the spec).
* `gittest objects FILE`: `git cat-file --batch` output of objects git made;
  checks each object's hash, `decode`, `encode ∘ decode` and
  `decode ∘ encode`, and that git's trees pass `canonical`.
* `gittest million`: the one-million-`a` NIST vectors.
-/

open Mochi.Git

def hexStr (h : Bytes) : String := String.ofList ((hex h).map fun b => Char.ofNat b.toNat)

def checkSha (path : String) : IO Nat := do
  let mut bad := 0
  for line in (← IO.FS.lines path) do
    match line.splitOn " " with
    | [m, d1, d256] =>
      let msg := ((unhex (ascii m)).getD []).toByteArray
      if hexStr (sha1Fn.digest msg) != d1 || hexStr (sha256Fn.digest msg) != d256 then
        IO.println s!"sha mismatch on {m}"; bad := bad + 1
    | _ => pure ()
  pure bad

/-- Split a batch stream into (claimed hash, object bytes). -/
partial def records (b : ByteArray) (i : Nat) (acc : Array (String × ByteArray)) :
    Array (String × ByteArray) :=
  match findByte b 0x0a i with
  | none => acc
  | some j =>
    match words (b.extract i j).data.toList with
    | [h, ty, size] =>
      let n := (parseDecimal size).getD 0
      let o := (ty ++ [0x20] ++ size ++ [0]).toByteArray ++ b.extract (j + 1) (j + 1 + n)
      records b (j + 2 + n) (acc.push (String.ofList (h.map fun c => Char.ofNat c.toNat), o))
    | _ => records b (j + 1) acc

def checkObjects (H : HashFn) (path : String) : IO Nat := do
  let b ← IO.FS.readBinFile path
  let mut bad := 0
  let mut n := 0
  for (h, o) in records b 0 #[] do
    n := n + 1
    let fail := fun (msg : String) => do IO.println s!"{h}: {msg}"; pure (bad + 1)
    if hexStr (H.digest o) != h then bad ← fail "hash"; continue
    match Obj.decode H.len o with
    | none => bad ← fail "decode failed"
    | some ob =>
      if ob.encode != o then bad ← fail "encode (decode b) ≠ b"
      else if Obj.decode H.len ob.encode != some ob then bad ← fail "decode (encode o) ≠ o"
      else match ob with
        | .tree es => if !canonical es then bad ← fail "git's tree is not canonical"
        | .commit c => if c.tree.isNone then bad ← fail "commit without tree"
        | _ => pure ()
  IO.println s!"{n} objects checked"
  pure bad

def main (args : List String) : IO UInt32 := do
  let bad ← match args with
    | ["sha", f] => checkSha f
    | ["objects", "sha1", f] => checkObjects sha1Fn f
    | ["objects", "sha256", f] => checkObjects sha256Fn f
    | ["bench"] => do
      let big := ByteArray.mk (Array.replicate (64 * 1000000) 7)
      let t0 ← IO.monoMsNow
      IO.println (hexStr (sha1Fn.digest big))
      let t1 ← IO.monoMsNow
      IO.println (hexStr (sha256Fn.digest big))
      let t2 ← IO.monoMsNow
      IO.println s!"64 MB: sha1 {t1 - t0} ms, sha256 {t2 - t1} ms"
      pure 0
    | ["million"] => do
      let m := (List.replicate 1000000 (0x61 : UInt8)).toByteArray
      let ok1 := hexStr (sha1Fn.digest m) == "34aa973cd4c4daa4f61eeb2bdbad27316534016f"
      let ok2 := hexStr (sha256Fn.digest m) ==
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
      IO.println s!"million a: sha1 {ok1}, sha256 {ok2}"
      pure (if ok1 && ok2 then 0 else 1)
    | _ => do IO.println "usage: gittest sha FILE | objects (sha1|sha256) FILE | million"; pure 1
  IO.println s!"{bad} failures"
  pure (if bad = 0 then 0 else 1)
