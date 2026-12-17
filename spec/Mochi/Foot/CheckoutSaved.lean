import Mochi.Foot.CheckoutPrefix
import Mochi.Foot.FlatBootReuse

namespace Mochi.Foot.Direct
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

theorem treeConflicts_of_flatten {ops : List Tree.Op} {t : List (Tree.Inode × Tree.Loc)}
    (hf : TreeK.flatten ⟨ops⟩ = some t) : treeConflicts ops = [] := by
  obtain ⟨hp,hr,hd⟩ := flatten_places hf
  have ht : lenientPlaces ops = t := by
    rw [placesOf_lenient (placesOf_some hp)] at hp
    exact Option.some.inj hp
  unfold treeConflicts
  dsimp only
  rw [ht, List.append_eq_nil_iff, List.filter_eq_nil_iff,
    List.map_eq_nil_iff, List.filter_eq_nil_iff]
  constructor
  · intro f h
    simpa only [beq_iff_eq] using placesOf_some hp f h
  · intro e he
    have rooted := List.all_eq_true.1 hr e he
    change ((TreeK.grow t (t.length + 1) []).contains e.1) = true at rooted
    simp only [rooted, Bool.not_true, Bool.false_or, Bool.not_eq_true, List.any_eq_false]
    intro e' he'
    have distinct := List.all_eq_true.1 (List.all_eq_true.1 hd e he) e' he'
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at distinct
    rcases distinct with h | h
    · simp [Ne.symm h]
    · simp [h]

def checkoutItemsRows (rows : FlatBootReuse.Rows) (now : Nat) (json : Bool) (ws : String)
    (R : Rd) (i : Nat) (dir : String) (marker : Base) : List WsNewB.Item :=
  let tops := (readSnap R i treePath).treeOps.toList
  let files := rows.filter fun r => !r.2.1.contains ".mochi"
  let prepared := files.map fun r => ((r.1,r.2.1),r.2.2.bind (fun ids => ids.mapM R.text))
  let conflicted := (prepared.filter fun (_,bs) => bs.isNone).map (·.1.2)
  let sd := Thunk.mk fun _ => sideData R
  let side := Thunk.mk fun _ => sidesFrom sd.get R
  let v := Thunk.mk fun _ => readView R i
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++ prepared.flatMap (fun (x,bs) => match bs with
      | some lines => [.act (mkParent dir x.2), .file (underDir dir x.2) lines]
      | none => (fileActsV side.get v.get dir x).map .act) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) (modesText tops (files.map fun r => (r.1,r.2.1))))] ++
    (checkoutOut json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

theorem checkoutItemsRows_flat (R : Rd) (i : Nat) (t : List (Tree.Inode × Tree.Loc))
    (hf : TreeK.flatten ⟨(readSnap R i treePath).treeOps.toList⟩ = some t)
    (now json ws dir marker) :
    checkoutItemsRows (flatRowsAt R i (liveFiles (readSnap R i treePath).treeOps.toList t))
      now json ws R i dir marker = checkoutItemsShared none now json ws R i dir marker := by
  simp only [checkoutItemsRows, checkoutItemsShared, lenientTree_clean hf,
    treeConflicts_of_flatten hf, flatRowsAt, List.filter_map, List.map_map,
    Function.comp_def, List.length_map, List.contains_nil, Bool.or_false,
    fileTextsTab, fileTextsRd, flatFileRd,
    show (fun (x : Tree.Inode × List String) => (x.1, x.2)) = id from rfl, List.map_id]
  rfl

theorem checkoutItemsRows_canonical (R : Rd) (i : Nat)
    (hn : FlatBootReuse.canonical R i ≠ []) (now json ws dir marker) :
    checkoutItemsRows (FlatBootReuse.canonical R i) now json ws R i dir marker =
      checkoutItemsShared none now json ws R i dir marker := by
  cases hf : TreeK.flatten ⟨(readSnap R i treePath).treeOps.toList⟩ with
  | none =>
    exact False.elim (hn (by simp [FlatBootReuse.canonical,flatRowsAt,flatSavedAt,hf]))
  | some t =>
    simpa only [FlatBootReuse.canonical,flatSavedAt,hf] using
      checkoutItemsRows_flat R i t hf now json ws dir marker

/-- An empty proposal cannot distinguish an empty tree from a conflicted one.
Misses, empty rows and other bases retain the original checkout. -/
def checkoutItemsSaved (old : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String)
    (marker : Base) : List WsNewB.Item :=
  match old with
  | some (c,rows) => if c = i ∧ rows ≠ [] then checkoutItemsRows rows now json ws R i dir marker
      else checkoutItemsTab tab now json ws R i dir marker
  | none => checkoutItemsTab tab now json ws R i dir marker

theorem checkoutItemsSaved_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (ht : TabIFor st tab)
    (now json ws i dir marker)
    (ho : ∀ c rows, old = some (c,rows) → c = i → rows = FlatBootReuse.canonical R i) :
    checkoutItemsSaved old tab now json ws R i dir marker =
      checkoutItemsTab tab now json ws R i dir marker := by
  cases old with
  | none => rfl
  | some pair =>
    rcases pair with ⟨c,rows⟩
    change (if c = i ∧ rows ≠ [] then _ else _) = _
    split
    · next h =>
      have he := ho c rows rfl h.1
      have hn : FlatBootReuse.canonical R i ≠ [] := by simpa only [← he] using h.2
      rw [he,checkoutItemsRows_canonical R i hn]
      rw [← checkoutItemsTab_eq_shared]
      rw [checkoutItemsTab_eq none I hR (fun t h => nomatch h),checkoutItemsTab_eq tab I hR ht]
    · rfl

def wsNewBytesSaved (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (b : Bytes)
    (now : Nat) (json : Bool) (n : String) (R : Rd) (i : Nat) : ByteArray :=
  let items := checkoutItemsSaved old tab now json n R i (wsDir n) (.change i)
  responseB 200 "application/octet-stream"
    (items.foldl (fun buf item => item.encB buf)
      (BCodec.encNatB items.length (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))))

theorem wsNewBytesSaved_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (ht : TabIFor st tab)
    (b now json n i)
    (ho : ∀ c rows, old = some (c,rows) → c = i → rows = FlatBootReuse.canonical R i) :
    wsNewBytesSaved old tab b now json n R i = wsNewBytesTab tab b now json n R i := by
  simp only [wsNewBytesSaved,wsNewBytesTab,checkoutItemsSaved_eq I hR old tab ht now json n i _ _ ho]

def checkoutItemsRowsMark (rows : FlatBootReuse.Rows) (now : Nat) (json : Bool) (ws : String)
    (R : Rd) (i : Nat) (dir : String) (marker : Marker) : List WsNewB.Item :=
  let tops := (readSnap R i treePath).treeOps.toList
  let files := rows.filter fun r => !r.2.1.contains ".mochi"
  let prepared := files.map fun r => ((r.1,r.2.1),r.2.2.bind (fun ids => ids.mapM R.text))
  let conflicted := (prepared.filter fun (_,bs) => bs.isNone).map (·.1.2)
  let sd := Thunk.mk fun _ => sideData R
  let side := Thunk.mk fun _ => sidesFrom sd.get R
  let v := Thunk.mk fun _ => readView R i
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++ prepared.flatMap (fun (x,bs) => match bs with
      | some lines => [.act (mkParent dir x.2), .file (underDir dir x.2) lines]
      | none => (fileActsV side.get v.get dir x).map .act) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) (modesText tops (files.map fun r => (r.1,r.2.1))))] ++
    (checkoutOutMark json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

theorem checkoutItemsRowsMark_ofBase (rows now json ws R i dir marker) :
    checkoutItemsRowsMark rows now json ws R i dir (.ofBase marker) = checkoutItemsRows rows now json ws R i dir marker := rfl

theorem checkoutItemsRowsMark_flat (R : Rd) (i : Nat) (t : List (Tree.Inode × Tree.Loc))
    (hf : TreeK.flatten ⟨(readSnap R i treePath).treeOps.toList⟩ = some t)
    (now json ws dir marker) :
    checkoutItemsRowsMark (flatRowsAt R i (liveFiles (readSnap R i treePath).treeOps.toList t))
      now json ws R i dir marker = checkoutItemsSharedMark none now json ws R i dir marker := by
  simp only [checkoutItemsRowsMark, checkoutItemsSharedMark, lenientTree_clean hf,
    treeConflicts_of_flatten hf, flatRowsAt, List.filter_map, List.map_map,
    Function.comp_def, List.length_map, List.contains_nil, Bool.or_false,
    fileTextsTab, fileTextsRd, flatFileRd,
    show (fun (x : Tree.Inode × List String) => (x.1, x.2)) = id from rfl, List.map_id]
  rfl

theorem checkoutItemsRowsMark_canonical (R : Rd) (i : Nat)
    (hn : FlatBootReuse.canonical R i ≠ []) (now json ws dir marker) :
    checkoutItemsRowsMark (FlatBootReuse.canonical R i) now json ws R i dir marker =
      checkoutItemsSharedMark none now json ws R i dir marker := by
  cases hf : TreeK.flatten ⟨(readSnap R i treePath).treeOps.toList⟩ with
  | none =>
    exact False.elim (hn (by simp [FlatBootReuse.canonical,flatRowsAt,flatSavedAt,hf]))
  | some t =>
    simpa only [FlatBootReuse.canonical,flatSavedAt,hf] using
      checkoutItemsRowsMark_flat R i t hf now json ws dir marker

def checkoutItemsSavedMark (old : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String)
    (marker : Marker) : List WsNewB.Item :=
  match old with
  | some (c,rows) => if c = i ∧ rows ≠ [] then checkoutItemsRowsMark rows now json ws R i dir marker
      else checkoutItemsTabMark tab now json ws R i dir marker
  | none => checkoutItemsTabMark tab now json ws R i dir marker

theorem checkoutItemsSavedMark_ofBase (old tab now json ws R i dir marker) :
    checkoutItemsSavedMark old tab now json ws R i dir (.ofBase marker) = checkoutItemsSaved old tab now json ws R i dir marker := rfl

theorem checkoutItemsSavedMark_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (ht : TabIFor st tab)
    (now json ws i dir marker)
    (ho : ∀ c rows, old = some (c,rows) → c = i → rows = FlatBootReuse.canonical R i) :
    checkoutItemsSavedMark old tab now json ws R i dir marker =
      checkoutItemsTabMark tab now json ws R i dir marker := by
  cases old with
  | none => rfl
  | some pair =>
    rcases pair with ⟨c,rows⟩
    change (if c = i ∧ rows ≠ [] then _ else _) = _
    split
    · next h =>
      have he := ho c rows rfl h.1
      have hn : FlatBootReuse.canonical R i ≠ [] := by simpa only [← he] using h.2
      rw [he,checkoutItemsRowsMark_canonical R i hn]
      rw [← checkoutItemsTabMark_eq_shared]
      rw [checkoutItemsTabMark_eq none I hR (fun t h => nomatch h),checkoutItemsTabMark_eq tab I hR ht]
    · rfl

def wsNewBytesSavedMark (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (b : Bytes)
    (now : Nat) (json : Bool) (n : String) (R : Rd) (i : Nat) (marker : Marker) : ByteArray :=
  let items := checkoutItemsSavedMark old tab now json n R i (wsDir n) marker
  responseB 200 "application/octet-stream"
    (items.foldl (fun buf item => item.encB buf)
      (BCodec.encNatB items.length (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))))

theorem wsNewBytesSavedMark_ofBase (old tab b now json n R i) :
    wsNewBytesSavedMark old tab b now json n R i (.ofBase (.change i)) = wsNewBytesSaved old tab b now json n R i := rfl

theorem wsNewBytesSavedMark_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (ht : TabIFor st tab)
    (b now json n i marker)
    (ho : ∀ c rows, old = some (c,rows) → c = i → rows = FlatBootReuse.canonical R i) :
    wsNewBytesSavedMark old tab b now json n R i marker = wsNewBytesTabMark tab b now json n R i marker := by
  simp only [wsNewBytesSavedMark,wsNewBytesTabMark,checkoutItemsSavedMark_eq I hR old tab ht now json n i _ _ ho]

def wsNewSaved (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (cache : KeyCache)
    (now : Nat) (rt : Http.Route) (req : Req) (R : Rd) : Option (List Action × ByteArray) :=
  match rt, req with
  | .proto b _, .agent (.wsNew n none json) inp =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match cachedFrontier cache R with
      | [f] => some ([event now "workspace_new" [("workspace", .str n), ("base", (Base.change f).toJ)]],
          wsNewBytesSaved old tab b now json n R f)
      | _ => none
    else none
  | .proto b _, .agent (.wsView n json) inp =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match cachedFrontier cache R with
      | [f] => some ([event now "workspace_new" [("workspace", .str n), ("base", (viewMarker [f]).toJ)]],
          wsNewBytesSavedMark old tab b now json n R f (viewMarker [f]))
      | _ => none
    else none
  | _, _ => none

theorem wsNewSaved_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (ht : TabIFor st tab)
    (cache now rt req)
    (ho : ∀ c rows, old = some (c,rows) → rows = FlatBootReuse.canonical R c) :
    wsNewSaved old tab cache now rt req R = wsNewPrefix tab cache now rt req R := by
  have he : ∀ b j n i, wsNewBytesSaved old tab b now j n R i = wsNewBytesTab tab b now j n R i := by
    intro b j n i
    apply wsNewBytesSaved_eq I hR old tab ht b now j n i
    intro c rows hs hc
    simpa only [← hc] using ho c rows hs
  have hm : ∀ b j n i marker, wsNewBytesSavedMark old tab b now j n R i marker = wsNewBytesTabMark tab b now j n R i marker := by
    intro b j n i marker
    apply wsNewBytesSavedMark_eq I hR old tab ht b now j n i marker
    intro c rows hs hc
    simpa only [← hc] using ho c rows hs
  simp only [wsNewSaved,wsNewPrefix,he,hm]
  rfl

#print axioms treeConflicts_of_flatten
#print axioms checkoutItemsRows_flat
#print axioms checkoutItemsRows_canonical
#print axioms checkoutItemsSaved_eq
#print axioms wsNewBytesSaved_eq
#print axioms wsNewSaved_eq
end Mochi.Foot.Direct
