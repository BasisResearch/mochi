import Mochi.Shell.FootRead
import Mochi.Foot.FlatBootReuse

/-! The daemon owns the store lock. Publish the canonical historical rows and
their existing v2 stamp together, payload first and stamp last. A checked
immutable prefix can seed the incremental producer after an offline append.
The provenance boundary is the same as FootRead.flatRows: hashes bind bytes;
they are not a proof that arbitrary bytes are canonical rows. -/
namespace Mochi.Shell.FlatBoot
open Mochi.Foot Mochi.Foot.FlatBootReuse Mochi.Impl.Fast

def table (r : Option SavedRows) : Option Mochi.Impl.Fast.TabI :=
  r.map fun x => tabOfRows x.1 (flatRowIds x.2)

theorem table_ok {R : Rd} {st : Mochi.Impl.Fast.FState} (I : st.Inv) (hR : R.Agrees st)
    (r : Option SavedRows) (hr : ∀ x, r = some x → x.2 = canonical R x.1) :
    TabIFor st (table r) := by
  intro t ht
  obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.1 ht
  subst he
  rcases x with ⟨c,rows⟩
  have h := hr (c,rows) hx
  dsimp only at h
  rw [h]
  exact saved_ok I hR c

def read (ob lb : ByteArray) (R : Rd) : IO (Option SavedRows × String) := do
  try
    let raw ← IO.FS.readBinFile FootRead.flatTabStampFile
    let (frames,endPos) := Mochi.Impl.Fast.readFramesB raw 0
    unless endPos == raw.size do return (none,"torn stamp")
    let [one] := frames | return (none,"invalid stamp frame")
    let some st := Mochi.Disk.headTreeStampB.decode one | return (none,"invalid stamp")
    unless st.covers (fun b => (FootRead.tabHash b).toNat) ob lb R.main.size do
      return (none,"store prefix changed")
    let data ← IO.FS.readBinFile FootRead.flatTabFile
    unless (FootRead.tabHash data).toNat == st.dataH do return (none,"payload hash mismatch")
    let some (c,rows) := flatSavedDataB.decode data | return (none,"invalid payload")
    unless st.base > 0 && R.main[st.base-1]? == some c do
      return (none,"historical base mismatch")
    return (some (c,rows),if st.coversExact (fun b => (FootRead.tabHash b).toNat) ob lb R.main.size
      then "exact" else "prefix")
  catch _ => return (none,"missing or unreadable cache")

def write (ob lb : ByteArray) (R : Rd) (r : SavedRows) : IO Bool := do
  try
    IO.FS.createDirAll FootRead.dir
    let data := flatSavedDataB.enc r ByteArray.empty
    unless ← Mochi.Disk.replaceTable FootRead.flatTabFile data do return false
    let stamp : Mochi.Disk.HeadTreeStamp :=
      { objLen := ob.size, objH := (FootRead.tabHash ob).toNat
        logLen := lb.size, logH := (FootRead.tabHash lb).toNat
        dataH := (FootRead.tabHash data).toNat, base := R.main.size }
    Mochi.Disk.replaceTable FootRead.flatTabStampFile
      (Mochi.Impl.Fast.frameB (Mochi.Disk.headTreeStampB.enc stamp ByteArray.empty))
  catch _ => return false

def start (ob lb : ByteArray) (cache : KeyCache) (R : Rd) : IO (Option SavedRows) := do
  let t0 ← IO.monoMsNow
  let (old,reason) ← read ob lb R
  let next := advance cache R old
  -- Force all row IDs before recording the phase or writing a stamp.
  let count := next.map (fun r => r.2.length) |>.getD 0
  let wrote ← if reason == "exact" then pure true else
    match next with | none => pure true | some r => write ob lb R r
  IO.eprintln s!"mochid: boot cache flat prefix: {if reason == "exact" then "reused" else if old.isSome then "advanced" else s!"rebuilt: {reason}"}; files={count} saved={wrote} wall_ms={(← IO.monoMsNow)-t0}"
  return next

/-- Persist after every successful store publication, not just at boot. The
unchanged-base path performs neither file reads nor a payload/stamp rewrite. -/
def publish (ref : IO.Ref (Option SavedRows)) (ob : Thunk ByteArray) (lb : ByteArray)
    (cache : KeyCache) (R : Rd) : IO (Option Mochi.Impl.Fast.TabI) := do
  let old ← ref.get
  if (old.map (·.1)) == R.main.back? then return table old
  let t0 ← IO.monoMsNow
  let next := advance cache R old
  let wrote ← match next with | none => pure true | some r => write ob.get lb R r
  ref.set next
  IO.eprintln s!"mochid: flat prefix publication: base={repr (next.map (·.1))} saved={wrote} wall_ms={(← IO.monoMsNow)-t0}"
  return table next

#print axioms table_ok
end Mochi.Shell.FlatBoot
