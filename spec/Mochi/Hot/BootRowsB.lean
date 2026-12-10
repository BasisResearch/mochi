import Mochi.Hot.BootRows
import Mochi.Impl.Fast.LoadB

/-!
# C16-R-load: `loadRows` from the files' bytes

`loadRows` (C27-P4) reads `.mochi/objects` as a `List UInt8` and its frames as
lists (on Cove: 9 GB a copy). `loadRowsB` reads the bytes as they come from the
file, with the object frames as slices (`Fast.readFramesB`, `Fast.FObjs.putB`).
`loadRowsB_eq`: it is `loadRows` on the files' bytes, so `loadRows_eq` and
`loadRows_fst` hold for it unchanged.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-- `loadRows` on the files' bytes. -/
def loadRowsB (ob lb : ByteArray) : Except String (FState × List (ChangeId × List Flag)) := do
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := objs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) {}
    | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  let (st, _, rows) ← rs.foldlM bootStep ({ (default : FState) with objs := os }, {}, #[])
  pure (st, rows.toList)

/-- **`loadRowsB` is `loadRows` on the files' bytes.** -/
theorem loadRowsB_eq (ob lb : ByteArray) : loadRowsB ob lb = loadRows ob.toList lb.toList := by
  unfold loadRowsB loadRows
  obtain ⟨h1, h2⟩ := objs_frames ob
  rcases hr : readFramesB ob 0 with ⟨objs, oend⟩
  rcases hl : readFrames ob.toList with ⟨objsL, otail⟩
  rw [hr, hl] at h1 h2
  simp only at h1 h2
  subst h1
  dsimp only
  rw [← h2, foldl_putB]
  rfl

end Mochi.Impl.Agent
