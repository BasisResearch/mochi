import Mochi.Impl.Repo
import Mochi.Impl.Codec

/-!
# Encodings of ops and change objects

Codecs (with their round-trip laws, by construction) for line ops, tree ops,
edits (whose op type depends on the key), changes, and change objects: a
Level A change plus the text of every line it inserts. Line text is payload
outside the Level A model, keyed by the inserting op's id.
-/

namespace Mochi.Impl

open Codec

def anchorC : Codec Lines.Anchor where
  enc
    | .start => [0]
    | .atom a => 1 :: encNat a
    | .stop => [2]
  dec
    | 0 :: r => some (.start, r)
    | 1 :: r => (decNat r).map fun (a, r) => (.atom a, r)
    | 2 :: r => some (.stop, r)
    | _ => none
  dec_enc a rest := by cases a <;> simp [decNat_encNat]

def lrawC : Codec Lines.Raw where
  enc
    | .ins u v => 0 :: (anchorC.enc u ++ anchorC.enc v)
    | .del x => 1 :: encNat x
  dec
    | 0 :: r => do
      let (u, r) ← anchorC.dec r
      let (v, r) ← anchorC.dec r
      pure (.ins u v, r)
    | 1 :: r => (decNat r).map fun (x, r) => (.del x, r)
    | _ => none
  dec_enc a rest := by cases a <;> simp [List.append_assoc, anchorC.dec_enc, decNat_encNat]

def lopC : Codec Lines.Op :=
  iso (prod nat (prod lrawC (list nat))) (fun (i, r, p) => ⟨i, r, p⟩) (fun o => (o.id, o.raw, o.past))
    fun _ => rfl

def parentC : Codec Tree.Parent where
  enc
    | .root => [0]
    | .inode d => 1 :: encNat d
  dec
    | 0 :: r => some (.root, r)
    | 1 :: r => (decNat r).map fun (d, r) => (.inode d, r)
    | _ => none
  dec_enc a rest := by cases a <;> simp [decNat_encNat]

/-- **The kind's bytes are backward compatible.** `file` is still `[0]` and `dir` still `[1]`,
the two bytes `bool`'s codec wrote before C27-R-modes, so every change object already in a
store decodes exactly as it did; `exe` and `link` take new tags after them. An unknown tag is a
decode failure rather than a silent `file`, so a kind from a newer peer is seen as the version
boundary it is (`Remote.versionLine`) instead of being read as a plain file. -/
def tkindC : Codec Tree.Kind where
  enc
    | .file => [0]
    | .dir => [1]
    | .exe => [2]
    | .link => [3]
  dec
    | 0 :: r => some (.file, r)
    | 1 :: r => some (.dir, r)
    | 2 :: r => some (.exe, r)
    | 3 :: r => some (.link, r)
    | _ => none
  dec_enc a rest := by cases a <;> rfl

def trawC : Codec Tree.Raw where
  enc
    | .mk p n k => 0 :: (parentC.enc p ++ string.enc n ++ tkindC.enc k)
    | .mv f p n => 1 :: (encNat f ++ parentC.enc p ++ string.enc n)
    | .rm f => 2 :: encNat f
    | .chmod f p n k => 3 :: (encNat f ++ parentC.enc p ++ string.enc n ++ tkindC.enc k)
  dec
    | 0 :: r => do
      let (p, r) ← parentC.dec r
      let (n, r) ← string.dec r
      let (k, r) ← tkindC.dec r
      pure (.mk p n k, r)
    | 1 :: r => do
      let (f, r) ← decNat r
      let (p, r) ← parentC.dec r
      let (n, r) ← string.dec r
      pure (.mv f p n, r)
    | 2 :: r => (decNat r).map fun (f, r) => (.rm f, r)
    | 3 :: r => do
      let (f, r) ← decNat r
      let (p, r) ← parentC.dec r
      let (n, r) ← string.dec r
      let (k, r) ← tkindC.dec r
      pure (.chmod f p n k, r)
    | _ => none
  dec_enc a rest := by
    cases a <;> simp [List.append_assoc, parentC.dec_enc, string.dec_enc, tkindC.dec_enc, decNat_encNat]

def topC : Codec Tree.Op :=
  iso (prod nat (prod trawC (list nat))) (fun (i, r, p) => ⟨i, r, p⟩) (fun o => (o.id, o.raw, o.past))
    fun _ => rfl

/-- The op codec at a key. -/
def opC : (p : Path) → Codec (repoRegistry.kindOf p).Op
  | [] => topC
  | _ :: _ => lopC

def pathC : Codec Path := list string

def editC : Codec (Edit repoRegistry) :=
  iso (sigma pathC opC) (fun e => ⟨e.1, e.2⟩) (fun e => ⟨e.path, e.op⟩) fun _ => rfl

def metaC : Codec Meta :=
  iso (prod string string) (fun (a, i) => ⟨a, i⟩) (fun m => (m.agent, m.intent)) fun _ => rfl

def changeC : Codec (Change repoRegistry) :=
  iso (prod nat (prod (list nat) (prod (list editC) (prod (list pathC) metaC))))
    (fun (i, d, e, r, m) => ⟨i, d, e, r, m⟩) (fun c => (c.id, c.deps, c.edits, c.reads, c.info))
    fun _ => rfl

/-- A change plus the text of each line it inserts. -/
structure ChangeObj where
  change : Change repoRegistry
  texts : List (Nat × Bytes)

def changeObjC : Codec ChangeObj :=
  iso (prod changeC (list (prod nat bytes))) (fun (c, t) => ⟨c, t⟩) (fun o => (o.change, o.texts))
    fun _ => rfl

theorem changeObj_roundtrip (o : ChangeObj) : changeObjC.decode (changeObjC.enc o) = some o :=
  changeObjC.decode_encode o

end Mochi.Impl
