import Mochi.Shell.FootRead

/-! Keep the cold table's rows through its auxiliary write, instead of
rebuilding every file's snapshot after writing those same rows. -/
namespace Mochi.Shell.FootRead
@[noinline] def landFlatRows (busy : Bool) (ob lb : ByteArray) (R : Mochi.Foot.Rd) :
    IO (Option (Mochi.ChangeId × List (Nat × List String × Option (List Nat)))) := do
  let changes := R.main.toList.length
  let kept ← try
      let raw ← IO.FS.readBinFile flatTabStampFile
      match (Mochi.Impl.Fast.readFramesB raw 0).1 with
      | [one] =>
        match Mochi.Disk.headTreeStampB.decode one with
        | none => pure none
        | some st =>
          if st.coversExact (fun b => (tabHash b).toNat) ob lb changes then
            let data ← IO.FS.readBinFile flatTabFile
            if (tabHash data).toNat == st.dataH then
              match Mochi.Foot.flatSavedDataB.decode data with
              | some (c, rows) => if R.main.contains c then pure (some (c, rows)) else pure none
              | none => pure none
            else pure none
          else pure none
      | _ => pure none
    catch _ => pure none
  if let some r := kept then return some r
  -- as in `headFiles`: on a busy store the write is skipped, so building the rows
  -- would be discarded. `Shell.FlatBoot.publish` is what keeps the stamp covering
  -- on a store a daemon lands into (change 1455), so a miss here means either no
  -- daemon has published yet or one is mid-publication -- in both cases the answer
  -- is to read without the table, not to rebuild it for nothing.
  if busy then return none
  let some fp ← pure (Mochi.Foot.flatSavedOf R) | return none
  let rows := Mochi.Foot.flatRowsAt R fp.c fp.files
  unless busy do
    try
      IO.FS.createDirAll dir
      let data := Mochi.Foot.flatSavedDataB.enc
        (fp.c, rows) ByteArray.empty
      if ← Mochi.Disk.replaceTable flatTabFile data then
        let st : Mochi.Disk.HeadTreeStamp :=
          { objLen := ob.size, objH := (tabHash ob).toNat
            logLen := lb.size, logH := (tabHash lb).toNat
            dataH := (tabHash data).toNat, base := changes }
        discard <| Mochi.Disk.replaceTable flatTabStampFile
          (Mochi.Impl.Fast.frameB (Mochi.Disk.headTreeStampB.enc st ByteArray.empty))
    catch _ => pure ()
  return some (fp.c, rows)


theorem landFlatRows_eq : @landFlatRows = @flatRows := by
  rfl

@[noinline] def landFlatTabShared (busy : Bool) (ob lb : ByteArray) (R : Mochi.Foot.Rd) :
    IO (Option Mochi.Impl.Fast.TabI) := do
  let some (c, rows) ← landFlatRows busy ob lb R | return none
  return some (Mochi.Foot.tabOfRows c (Mochi.Foot.flatRowIds rows))

theorem landFlatTabShared_eq : @landFlatTabShared = @flatTab := by
  funext busy ob lb R
  simp only [landFlatTabShared,flatTab,landFlatRows_eq]
  rfl

#print axioms landFlatRows_eq
#print axioms landFlatTabShared_eq
end Mochi.Shell.FootRead
