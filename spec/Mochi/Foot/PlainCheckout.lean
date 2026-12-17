import Mochi.Foot.TreeHeadMemo
import Mochi.Foot.PrepareResolve

/-! A complete compact-metadata scan can certify that every stored tree op
has a plain mode. In that case a saved-row checkout needs no expanded tree
for its mode manifest. Unknown entries and special modes keep the old path. -/
namespace Mochi.Foot.PlainCheckout
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def rawPlain : Tree.Raw → Bool
  | .mk _ _ k => k != .exe && k != .link
  | .chmod _ _ _ k => k != .exe && k != .link
  | _ => true

def editPlain (e : CEdit) : Bool := rawPlain e.traw

def guard (cache : KeyCache) (R : Rd) : Bool :=
  R.storeOrder.toList.all fun i => ((readKeysCache R.obj cache i).map fun m => m.tree.all editPlain).getD false

theorem raw_ok (x : Tree.Op) (h : rawPlain x.raw = true) :
    x.modeKind ≠ some .exe ∧ x.modeKind ≠ some .link := by
  cases x with
  | mk id raw past => cases raw <;> simp_all [rawPlain,Tree.Op.modeKind]

theorem exp_ok (es : List CEdit) (h : es.all editPlain = true) (pre : List Nat)
    (x : Tree.Op) (hx : x ∈ treeExp pre es) : rawPlain x.raw = true := by
  induction es generalizing pre with
  | nil => simp [treeExp] at hx
  | cons e es ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [treeExp,List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact ih h.2 _ hx

theorem snapshot_ok (cache : KeyCache) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (hc : cache.Valid R) (hg : guard cache R = true)
    (i : Nat) (x : Tree.Op) (hx : x ∈ (readSnap R i treePath).treeOps.toList) :
    x.modeKind ≠ some .exe ∧ x.modeKind ≠ some .link := by
  rw [readSnap_eq hR I] at hx
  obtain ⟨c,hcst,hx⟩ := I.snapTree i x hx
  have hin : c ∈ R.storeOrder.toList := by rw [hR.storeOrder]; exact (I.ordMem c).2 hcst
  have hm := List.all_eq_true.mp hg c hin
  obtain ⟨o,hos⟩ := FState.get_of_contains hcst
  have ho : R.obj c = some o := (hR.obj c).trans hos
  have ht : (atKey o.edits []).all editPlain = true := by
    simpa only [KeyCache.read_eq cache R hc,ho,Option.map_some,Option.getD_some,changeKeys] using hm
  rw [I.treeOps c o hos] at hx
  exact raw_ok x (exp_ok _ ht _ x hx)

theorem modes_nil (ops : List Tree.Op)
    (h : ∀ x ∈ ops, x.modeKind ≠ some .exe ∧ x.modeKind ≠ some .link) (files) :
    modesText ops files = [] := by
  have hk (f : Nat) (k : Tree.Kind) (hm : k ∈ TreeK.modeTargets ops f) : k ≠ .exe ∧ k ≠ .link := by
    simp only [TreeK.modeTargets,List.mem_eraseDups,List.mem_filterMap] at hm
    obtain ⟨x,hx,he⟩ := hm
    have hx' := (List.mem_filter.mp hx).1
    split at he
    · cases he
    · have hh := h x hx'
      exact ⟨fun e => hh.1 (he.trans (congrArg some e)),fun e => hh.2 (he.trans (congrArg some e))⟩
  unfold modesText
  apply List.flatMap_eq_nil_iff.mpr
  intro x hx
  rcases x with ⟨f,p⟩
  have hs (k : Tree.Kind) (he : TreeK.modeOf ops f = some k) : k ≠ .exe ∧ k ≠ .link := by
    unfold TreeK.modeOf at he
    cases hh : TreeK.modeTargets ops f with
    | nil => simp [hh] at he
    | cons a as =>
      cases as with
      | nil => simp only [hh,Option.some.injEq] at he; subst k; exact hk f a (by simp [hh])
      | cons b bs => simp [hh] at he
  cases he : TreeK.modeOf ops f with
  | none => simp [he]
  | some k => cases k <;> simp_all

def rows (rows : FlatBootReuse.Rows) (now : Nat) (json : Bool) (ws : String)
    (R : Rd) (i : Nat) (dir : String) (marker : Base) : List WsNewB.Item :=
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
     .act (safeWrite (modesFile dir) [])] ++
    (checkoutOut json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]


theorem rows_eq (cache : KeyCache) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (hc : cache.Valid R) (hg : guard cache R = true)
    (rs now json ws i dir marker) :
    rows rs now json ws R i dir marker = Direct.checkoutItemsRows rs now json ws R i dir marker := by
  simp only [rows,Direct.checkoutItemsRows,modes_nil _ (snapshot_ok cache I hR hc hg i)]
  rfl

def items (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (cache : KeyCache)
    (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String)
    (marker : Base) : List WsNewB.Item :=
  match old with
  | some (c,rs) => if c = i ∧ rs ≠ [] then
      if guard cache R then rows rs now json ws R i dir marker
      else Direct.checkoutItemsRows rs now json ws R i dir marker
    else Direct.checkoutItemsTab tab now json ws R i dir marker
  | none => Direct.checkoutItemsTab tab now json ws R i dir marker

theorem items_eq (cache : KeyCache) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (hc : cache.Valid R) (old tab now json ws i dir marker) :
    items old tab cache now json ws R i dir marker =
      Direct.checkoutItemsSaved old tab now json ws R i dir marker := by
  cases old with
  | none => rfl
  | some x =>
    rcases x with ⟨c,rs⟩
    by_cases hg : guard cache R = true
    · simp only [items,Direct.checkoutItemsSaved,hg,ite_true,rows_eq cache I hR hc hg]
    · simp only [items,Direct.checkoutItemsSaved,hg,Bool.false_eq_true,ite_false]

def bytes (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (cache : KeyCache) (b : Bytes)
    (now : Nat) (json : Bool) (n : String) (R : Rd) (i : Nat) : ByteArray :=
  let xs := items old tab cache now json n R i (wsDir n) (.change i)
  responseB 200 "application/octet-stream"
    (xs.foldl (fun buf item => item.encB buf)
      (BCodec.encNatB xs.length (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))))

theorem bytes_eq (cache : KeyCache) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (hc : cache.Valid R) (old tab b now json n i) :
    bytes old tab cache b now json n R i = Direct.wsNewBytesSaved old tab b now json n R i := by
  simp only [bytes,Direct.wsNewBytesSaved,items_eq cache I hR hc]

@[noinline] def ws (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (cache : KeyCache)
    (now : Nat) (rt : Http.Route) (req : Req) (R : Rd) : Option (List Action × ByteArray) :=
  let Q := LandTextCache.reader tab (TreeHeadMemo.reader cache R)
  match rt,req with
  | .proto b _,.agent (.wsNew n none json) inp =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match cachedFrontier cache Q with
      | [f] => some ([event now "workspace_new" [("workspace",.str n),("base",(Base.change f).toJ)]],
          bytes old tab cache b now json n Q f)
      | _ => none
    else none
  -- a read-only head view is served exactly as `Direct.wsNewSaved` serves it: this route
  -- only has a faster `wsNew` to offer, and dropping the `.wsView` arm would have made the
  -- daemon fall through for a command the function it must equal does answer (it also broke
  -- `ws_eq`'s `rfl`, which is how it was caught rather than by a view coming back empty).
  | .proto b w,.agent (.wsView n json) inp =>
    Direct.wsNewSaved old tab cache now (.proto b w) (.agent (.wsView n json) inp) Q
  | _,_ => none

theorem ws_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old tab now rt req) :
    ws old tab cache now rt req R = Direct.wsNewSaved old tab cache now rt req R := by
  simp only [ws,LandTextCache.reader_eq,TreeHeadMemo.reader_eq hl I hR cache hc,
    Direct.wsNewSaved,bytes_eq cache I hR hc]
  rfl

#print axioms items_eq
#print axioms bytes_eq
#print axioms ws_eq

#print axioms raw_ok
#print axioms exp_ok
#print axioms snapshot_ok
#print axioms modes_nil
#print axioms rows_eq
end Mochi.Foot.PlainCheckout
