import Mochi.Remote.HeadCkS
import Mochi.Foot.Reads

/-! Exact path references for status and canonical baseline hints. A reference
is used only after comparing complete byte arrays, never matching hashes. -/
namespace Mochi.Remote.StatusRefs
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

abbrev Refs := List (List String × Option ByteArray)
abbrev Dict := Std.HashMap (List String) ByteArray

def packOne (d : Dict) (p : List String × ByteArray) : List String × Option ByteArray :=
  match d[p.1]? with
  | some b => if eqB p.2 b then (p.1, none) else (p.1, some p.2)
  | none => (p.1, some p.2)

def unpackOne (d : Dict) (p : List String × Option ByteArray) : Option (List String × ByteArray) :=
  match p.2 with
  | some b => some (p.1, b)
  | none => d[p.1]?.map (p.1, ·)

theorem unpack_pack_one (d : Dict) (p : List String × ByteArray) :
    unpackOne d (packOne d p) = some p := by
  rcases p with ⟨p, b⟩
  simp only [packOne]
  cases hd : d[p]? with
  | none => rfl
  | some v =>
    dsimp only
    split
    · next h =>
      have hb : b = v := BA.toList_inj ((eqB_iff b v).mp h)
      cases hb
      simp only [unpackOne, hd, Option.map_some]
    · rfl

def pack (base files : WorkspaceB) : Refs :=
  let d := PathCache.firstMap base
  files.map (packOne d)

def unpack (base : WorkspaceB) (rs : Refs) : Option WorkspaceB :=
  let d := PathCache.firstMap base
  rs.mapM (unpackOne d)

theorem unpack_pack (base files : WorkspaceB) : unpack base (pack base files) = some files := by
  unfold unpack pack
  induction files with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mapM_cons, unpack_pack_one, Option.bind_some]
    rw [ih]
    rfl

-- The actual workspace base and the immutable reference dictionary's base may
-- differ after land/refresh. The old dictionary remains an exact dictionary.
abbrev Request := String × Bool × Nat × Nat × Refs
abbrev Hint := Nat × Refs
abbrev Envelope := ByteArray × Option Hint

def refsC : Codec Refs := Codec.list (Codec.prod (Codec.list Codec.string) (Codec.option Codec.barr))
def refsB : BCodec refsC := BCodec.list (BCodec.prod (BCodec.list BCodec.string) (BCodec.option BCodec.barr))
def requestC : Codec Request := Codec.prod Codec.string (Codec.prod Codec.bool (Codec.prod Codec.nat (Codec.prod Codec.nat refsC)))
def requestB : BCodec requestC := BCodec.prod BCodec.string (BCodec.prod BCodec.bool (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat refsB)))
def hintC : Codec Hint := Codec.prod Codec.nat refsC
def hintB : BCodec hintC := BCodec.prod BCodec.nat refsB
def envelopeC : Codec Envelope := Codec.prod Codec.barr (Codec.option hintC)
def envelopeB : BCodec envelopeC := BCodec.prod BCodec.barr (BCodec.option hintB)
def basisC : Codec (Nat × WorkspaceB) := Codec.prod Codec.nat (Codec.list (Codec.prod (Codec.list Codec.string) Codec.barr))
def basisB : BCodec basisC := BCodec.prod BCodec.nat (BCodec.list (BCodec.prod (BCodec.list BCodec.string) BCodec.barr))
/-- The manifest a client diffs against (C31-R-wsnew-delta): a change number and
`FlatBootReuse.Rows`, one row per live file as (inode, path, the file's text ids).
Equal id lists mean equal bytes, because `fileTextsTab` resolves a file as
`ids.mapM R.text` -- so a client that kept the rows of its own base can name
exactly the paths whose contents it needs, without the daemon reading its tree.
A row whose ids are `none` is a file the flat path could not resolve: its
contents must be fetched, and it is never taken for unchanged. -/
abbrev Row := Nat × List String × Option (List Nat)
def rowC : Codec Row := Codec.prod Codec.nat (Codec.prod (Codec.list Codec.string) (Codec.option (Codec.list Codec.nat)))
def rowB : BCodec rowC := BCodec.prod BCodec.nat (BCodec.prod (BCodec.list BCodec.string) (BCodec.option (BCodec.list BCodec.nat)))
def rowsC : Codec (Nat × List Row) := Codec.prod Codec.nat (Codec.list rowC)
def rowsB : BCodec rowsC := BCodec.prod BCodec.nat (BCodec.list rowB)

/-- What a compact checkout sends (C31-R-wsnew-delta): the paths and text ids
the client already holds, and the ordinary checkout request unchanged beside
them. Keeping the inner request whole is what makes this additive -- it is
decoded, planned, reserved and audited exactly as `POST /api/v1` is, and the
manifest only subtracts files from the reply. -/
abbrev Held := List (List String × Option (List Nat))
def heldC : Codec Held := Codec.list (Codec.prod (Codec.list Codec.string) (Codec.option (Codec.list Codec.nat)))
def heldB : BCodec heldC := BCodec.list (BCodec.prod (BCodec.list BCodec.string) (BCodec.option (BCodec.list BCodec.nat)))
def checkoutC : Codec (Held × ByteArray) := Codec.prod heldC Codec.barr
def checkoutB : BCodec checkoutC := BCodec.prod heldB BCodec.barr

def cacheC : Codec (String × Nat × WorkspaceB) := Codec.prod Codec.string basisC
def cacheB : BCodec cacheC := BCodec.prod BCodec.string basisB
-- A small atomic overlay, always relative to the full immutable dictionary.
-- The origin number binds it to that dictionary across interrupted updates.
abbrev Tip := String × Nat × Hint
def tipC : Codec Tip := Codec.prod Codec.string (Codec.prod Codec.nat hintC)
def tipB : BCodec tipC := BCodec.prod BCodec.string (BCodec.prod BCodec.nat hintB)

def encode {α : Type} {c : Codec α} (bc : BCodec c) (x : α) : ByteArray := bc.enc x ByteArray.empty

theorem decode_encode {α : Type} {c : Codec α} (bc : BCodec c) (x : α) :
    bc.decode (encode bc x) = some x := by
  rw [BCodec.decode_eq, encode, bc.enc_ok]
  simp only [ByteArray.toList_empty, List.nil_append, Codec.decode_encode]

/-- Canonical baseline bytes are decoded against the exact original request
files, establishing agreement rather than relying on a file hash. -/
theorem hint_roundtrip (n : Nat) (sent canonical : WorkspaceB) :
    ((hintB.decode (encode hintB (n, pack sent canonical))).bind fun (i, rs) =>
      (unpack sent rs).map (i, ·)) = some (n, canonical) := by
  rw [decode_encode]
  simp only [Option.bind_some, unpack_pack, Option.map_some]

theorem envelope_roundtrip (body : ByteArray) (hint : Option Hint) :
    (envelopeB.decode (encode envelopeB (body, hint))).map Prod.fst = some body := by
  rw [decode_encode]; rfl

theorem basis_roundtrip (n : Nat) (canonical : WorkspaceB) :
    basisB.decode (encode basisB (n, canonical)) = some (n, canonical) := decode_encode _ _

theorem rows_roundtrip (n : Nat) (rs : List Row) :
    rowsB.decode (encode rowsB (n, rs)) = some (n, rs) := decode_encode _ _

/-- The inner request survives the wrapper byte for byte, so a compact checkout
is the ordinary checkout with a manifest beside it. -/
theorem checkout_roundtrip (held : Held) (inner : ByteArray) :
    checkoutB.decode (encode checkoutB (held, inner)) = some (held, inner) := decode_encode _ _

theorem tip_roundtrip (url : String) (origin n : Nat) (base canonical : WorkspaceB) :
    ((tipB.decode (encode tipB (url, origin, n, pack base canonical))).bind fun (u, k, m, rs) =>
      (unpack base rs).map fun fs => (u, k, m, fs)) = some (url, origin, n, canonical) := by
  rw [decode_encode]
  simp only [Option.bind_some, unpack_pack, Option.map_some]

#print axioms unpack_pack
#print axioms hint_roundtrip
#print axioms envelope_roundtrip
#print axioms basis_roundtrip
#print axioms rows_roundtrip
#print axioms checkout_roundtrip
#print axioms tip_roundtrip
end Mochi.Remote.StatusRefs
