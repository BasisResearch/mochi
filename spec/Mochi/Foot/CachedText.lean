import Mochi.Foot.CachedAfter

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Disk

/-- The immutable owner table's ordering is supplied as data to the lookup
closure, so reading a line never scans that table to establish its order. -/
@[noinline] def mappedTextSorted (D : RdTables) (tm : Mmap)
    (fallback : Nat → Option ByteArray) (sorted : Bool) (x : Nat) : Option ByteArray :=
  if D.mono && sorted then
    match lookupM tm x with
    | some (off,packed) =>
      if ownerOfA D.owners x == some (packed / textPackBase) then
        some (D.objects.slice off (packed % textPackBase))
      else fallback x
    | none => fallback x
  else fallback x

theorem mappedTextSorted_eq (D : RdTables) (tm : Mmap) (fallback : Nat → Option ByteArray) :
    mappedTextSorted D tm fallback (ownerSorted D.owners) = mappedTextRd D tm fallback := by
  funext x
  rfl

@[noinline] def preparedStoreText (D : RdTables) (textIndex : Option Mmap) : StoreRd :=
  let R := cachedDiskReads D
  let R := match textIndex with
    | none => R
    | some tm =>
      let sorted := ownerSorted D.owners
      {R with text := mappedTextSorted D tm R.text sorted}
  ⟨tipRead R,rawObjectRd D⟩

theorem preparedStoreText_eq (D : RdTables) (textIndex : Option Mmap) :
    preparedStoreText D textIndex = preparedStoreCached D textIndex := by
  unfold preparedStoreText preparedStoreCached
  cases textIndex with
  | none => rfl
  | some tm => simp only [mappedTextSorted_eq]

theorem opsCachedTextPrepared_sound (prov rows) {D : RdTables} {textIndex : Option Mmap}
    {objects : Thunk ByteArray} {log : ByteArray} {st : FState}
    (hl : FState.loadB objects.get log = .ok st) (I : st.Inv)
    (hD : D.Written objects.get log) (hT : TextIndexWritten D textIndex) :
    RdMachine.FOk2 (opsCachedAfter prov rows objects log (preparedStoreText D textIndex))
      (fun now req T => TreeGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  rw [preparedStoreText_eq]
  exact opsCachedAfterPrepared_sound prov rows hl I hD hT

#print axioms mappedTextSorted_eq
#print axioms preparedStoreText_eq
#print axioms opsCachedTextPrepared_sound
end Mochi.Foot
