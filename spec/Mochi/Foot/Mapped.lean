import Mochi.Disk.TextMap
import Mochi.Foot.KeyRead
import Mochi.Foot.TipRead
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Disk

/-- The same table-byte and numeric bounds certificate as the mapped change
index. A failed auxiliary writer leaves the original read path in place. -/
def TextIndexWritten (D : RdTables) : Option Mmap → Prop
  | none => True
  | some tm => tm.model = encIx (textSpanRows D) ∧
      Fits (ixCells (textSpanRows D)) ∧ (ixCells (textSpanRows D)).length < 256^8

def preparedStore (D : RdTables) (textIndex : Option Mmap) : StoreRd :=
  let raw := match textIndex with
    | some tm => storeRdMappedTexts D tm
    | none => storeRdDiskAll D
  {raw with reads := tipRead raw.reads}

theorem preparedStore_eq {D : RdTables} {textIndex : Option Mmap} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb)
    (hT : TextIndexWritten D textIndex) : preparedStore D textIndex = storeRdDiskAll D := by
  have hR := (storeRdDiskAll_agrees hl I hD).reads
  cases textIndex with
  | none =>
    dsimp only [preparedStore]
    rw [tipRead_eq I hR]
  | some tm =>
    dsimp only [preparedStore]
    rw [storeRdMappedTexts_eq D tm hT.1 hT.2.1 hT.2.2,tipRead_eq I hR]

theorem preparedStore_agrees {D : RdTables} {textIndex : Option Mmap} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb)
    (hT : TextIndexWritten D textIndex) : (preparedStore D textIndex).Agrees st := by
  rw [preparedStore_eq hl I hD hT]
  exact storeRdDiskAll_agrees hl I hD

/-- Concrete boot/after/plan obligations for the mapped shell's actual operations. -/
theorem opsPrepared_sound (prov rows) {D : RdTables} {textIndex : Option Mmap}
    {objects : Thunk ByteArray} {log : ByteArray} {st : FState}
    (hl : FState.loadB objects.get log = .ok st) (I : st.Inv)
    (hD : D.Written objects.get log) (hT : TextIndexWritten D textIndex) :
    RdMachine.FOk2 (RdMachine.opsKey prov rows objects log (preparedStore D textIndex))
      (mkOfGT prov rows none none) :=
  RdMachine.opsKey_sound prov rows hl (preparedStore_agrees hl I hD hT)

#print axioms preparedStore_eq
#print axioms opsPrepared_sound
end Mochi.Foot
