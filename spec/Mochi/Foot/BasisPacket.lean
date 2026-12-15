import Mochi.Foot.SavedBasis
import Mochi.Remote.StatusRefs
import Mochi.Foot.RefreshBytes

/-! Run a cold historical basis in the existing bounded child. The packet
contains exactly the old optional workspace; cache guards and updates stay
with the parent. No graph or loaded state crosses the pipe. -/
namespace Mochi.Foot.BasisPacket
open Mochi.Impl Mochi.Impl.Fast Mochi.Remote

def wire := BCodec.option StatusRefs.basisB

def encode (n : Nat) (fs : Option WorkspaceB) : ByteArray :=
  StatusRefs.encode wire (fs.map (n, ·))

def decode (bytes : ByteArray) : Option (Option WorkspaceB) :=
  (wire.decode bytes).map (Option.map Prod.snd)

theorem decode_encode (n : Nat) (fs : Option WorkspaceB) :
    decode (encode n fs) = some fs := by
  unfold decode encode
  rw [StatusRefs.decode_encode]
  cases fs <;> rfl

@[noinline] def produce (saved : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (R : Rd) (n : Nat) (_ : Unit) : ByteArray :=
  encode n (SavedBasis.basis saved tab R n)

theorem produce_eq (saved : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (R : Rd) (n : Nat) :
    decode (produce saved tab R n ()) = some (SavedBasis.basis saved tab R n) :=
  decode_encode _ _

@[noinline] def produceAny (R : Rd) (n : Nat) (_ : Unit) : ByteArray :=
  encode n (some (RefreshRd.viewFilesAnyB R (some n)))

theorem produceAny_eq (R : Rd) (n : Nat) :
    decode (produceAny R n ()) = some (some (RefreshRd.viewFilesAnyB R (some n))) :=
  decode_encode _ _

/-- Reuse byte-identical files from any dictionary already held by the parent.
The dictionary need not be canonical: unpack_pack is unconditional. -/
def refsWire := BCodec.option StatusRefs.hintB

def encodeRefs (base : WorkspaceB) (n : Nat) (fs : Option WorkspaceB) : ByteArray :=
  StatusRefs.encode refsWire (fs.map fun w => (n,StatusRefs.pack base w))

def decodeRefs (base : WorkspaceB) (bytes : ByteArray) : Option (Option WorkspaceB) := do
  let packet ← refsWire.decode bytes
  match packet with
  | none => some none
  | some (_,rs) => (StatusRefs.unpack base rs).map some

theorem decodeRefs_encodeRefs (base : WorkspaceB) (n : Nat) (fs : Option WorkspaceB) :
    decodeRefs base (encodeRefs base n fs) = some fs := by
  unfold decodeRefs encodeRefs
  rw [StatusRefs.decode_encode]
  cases fs <;> simp [bind,Option.bind,StatusRefs.unpack_pack]

@[noinline] def produceRefs (base : WorkspaceB) (saved : Option FlatBootReuse.SavedRows)
    (tab : Option TabI) (R : Rd) (n : Nat) (_ : Unit) : ByteArray :=
  encodeRefs base n (SavedBasis.basis saved tab R n)

theorem produceRefs_eq (base : WorkspaceB) (saved : Option FlatBootReuse.SavedRows)
    (tab : Option TabI) (R : Rd) (n : Nat) :
    decodeRefs base (produceRefs base saved tab R n ()) = decode (produce saved tab R n ()) := by
  rw [produceRefs,decodeRefs_encodeRefs,produce_eq]

@[noinline] def produceAnyRefs (base : WorkspaceB) (R : Rd) (n : Nat) (_ : Unit) : ByteArray :=
  encodeRefs base n (some (RefreshRd.viewFilesAnyB R (some n)))

theorem produceAnyRefs_eq (base : WorkspaceB) (R : Rd) (n : Nat) :
    decodeRefs base (produceAnyRefs base R n ()) = decode (produceAny R n ()) := by
  rw [produceAnyRefs,decodeRefs_encodeRefs,produceAny_eq]

/-- The existing compact snapshot reader gives the same historical basis
under the daemon's original loaded-state and key-cache invariants. -/
theorem produceRefs_keys_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (base : WorkspaceB)
    (saved : Option FlatBootReuse.SavedRows) (tab : Option TabI) (n : Nat) :
    decodeRefs base (produceRefs base saved tab (snapshotKeysReader cache R) n ()) =
      decode (produce saved tab R n ()) := by
  rw [snapshotKeysReader_eq hl I hR cache hc]
  exact produceRefs_eq _ _ _ _ _

theorem produceAnyRefs_keys_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (base : WorkspaceB) (n : Nat) :
    decodeRefs base (produceAnyRefs base (snapshotKeysReader cache R) n ()) =
      decode (produceAny R n ()) := by
  rw [snapshotKeysReader_eq hl I hR cache hc]
  exact produceAnyRefs_eq _ _ _

/-- Boot-prefix history uses compact replay. Appended changes keep the
existing framed reader, whose unchanged-file shortcut is already cheaper. -/
def basisReader (cache : KeyCache) (R : Rd) (n : Nat) : Rd :=
  if cache.entries.contains n then snapshotKeysReader cache R else R

theorem basisReader_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (n : Nat) :
    basisReader cache R n = R := by
  unfold basisReader
  split
  · exact snapshotKeysReader_eq hl I hR cache hc
  · rfl

theorem produceRefs_reader_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (base : WorkspaceB)
    (saved : Option FlatBootReuse.SavedRows) (tab : Option TabI) (n : Nat) :
    decodeRefs base (produceRefs base saved tab (basisReader cache R n) n ()) =
      decode (produce saved tab R n ()) := by
  rw [basisReader_eq hl I hR cache hc]
  exact produceRefs_eq _ _ _ _ _

theorem produceAnyRefs_reader_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (base : WorkspaceB) (n : Nat) :
    decodeRefs base (produceAnyRefs base (basisReader cache R n) n ()) =
      decode (produceAny R n ()) := by
  rw [basisReader_eq hl I hR cache hc]
  exact produceAnyRefs_eq _ _ _

/-- A boot with a known head already gave that snapshot the exact fast head
reader. Preserve it too, while accelerating older prefix snapshots. -/
def basisReaderAt (bootHead : Option Nat) (cache : KeyCache) (R : Rd) (n : Nat) : Rd :=
  if bootHead == some n then R else basisReader cache R n

theorem basisReaderAt_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (bootHead : Option Nat) (cache : KeyCache) (hc : cache.Valid R) (n : Nat) :
    basisReaderAt bootHead cache R n = R := by
  unfold basisReaderAt
  split
  · rfl
  · exact basisReader_eq hl I hR cache hc n

theorem produceRefs_readerAt_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (bootHead : Option Nat) (cache : KeyCache) (hc : cache.Valid R) (base : WorkspaceB)
    (saved : Option FlatBootReuse.SavedRows) (tab : Option TabI) (n : Nat) :
    decodeRefs base (produceRefs base saved tab (basisReaderAt bootHead cache R n) n ()) =
      decode (produce saved tab R n ()) := by
  rw [basisReaderAt_eq hl I hR bootHead cache hc]
  exact produceRefs_eq _ _ _ _ _

theorem produceAnyRefs_readerAt_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (bootHead : Option Nat) (cache : KeyCache) (hc : cache.Valid R) (base : WorkspaceB) (n : Nat) :
    decodeRefs base (produceAnyRefs base (basisReaderAt bootHead cache R n) n ()) =
      decode (produceAny R n ()) := by
  rw [basisReaderAt_eq hl I hR bootHead cache hc]
  exact produceAnyRefs_eq _ _ _

#print axioms basisReaderAt_eq
#print axioms produceRefs_readerAt_eq
#print axioms produceAnyRefs_readerAt_eq

#print axioms basisReader_eq
#print axioms produceRefs_reader_eq
#print axioms produceAnyRefs_reader_eq

#print axioms produceRefs_keys_eq
#print axioms produceAnyRefs_keys_eq

#print axioms decodeRefs_encodeRefs
#print axioms produceRefs_eq
#print axioms produceAnyRefs_eq

#print axioms produceAny_eq

#print axioms decode_encode
#print axioms produce_eq
end Mochi.Foot.BasisPacket
