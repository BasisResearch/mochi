import Mochi.Foot.PlainCheckout

/-! # A checkout answered with only what the client does not hold
(C31-R-wsnew-delta)

Everything here is NEW. It lives in its own module so that `CheckoutSaved.lean`
and `PlainCheckout.lean` stay byte-identical to what they were: a declaration
added beside a proved one can change how that one elaborates -- its `match`
auxiliaries, and so the equation lemmas a `simp only [ws]` proof is built from --
and `ws_eq`'s own meaning with it. Keeping the delta out of those files means no
declaration in them can change at all, which is what POLICY-A asks for (2091 was
RED for exactly this: `ws_eq` reported as meaning-changed with nothing in its
statement or its source altered).

`wsDelta_all` and `bytesDelta_all` say the same thing from the other side:
keeping every item is the planner and the reply that were there before, so a
request that sends no manifest is answered exactly as it was.
-/

namespace Mochi.Foot.Direct
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- The same checkout, with the files the client already holds left out
(C31-R-wsnew-delta). `keep` is decided per item by comparing the client's
manifest with this base's rows: equal text-id lists mean equal bytes, because
`fileTextsTab` resolves a file as `ids.mapM R.text`, so dropping such an item
leaves the client with the bytes it would have been sent. Everything else --
the audit event, the `.mochi` files, the modes manifest, the reservation -- is
the original checkout's, because this filters the item list and changes nothing
about how it is built or ordered. -/
def wsNewBytesDelta (keep : WsNewB.Item → Bool) (old : Option FlatBootReuse.SavedRows)
    (tab : Option TabI) (b : Bytes) (now : Nat) (json : Bool) (n : String) (R : Rd) (i : Nat) :
    ByteArray :=
  let items := (checkoutItemsSaved old tab now json n R i (wsDir n) (.change i)).filter keep
  responseB 200 "application/octet-stream"
    (items.foldl (fun buf item => item.encB buf)
      (BCodec.encNatB items.length (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))))

/-- Keeping everything is the checkout that was there before: a request that
sends no manifest is answered exactly as it was. -/
theorem wsNewBytesDelta_all (old : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (b : Bytes) (now : Nat) (json : Bool) (n : String) (R : Rd) (i : Nat) :
    wsNewBytesDelta (fun _ => true) old tab b now json n R i = wsNewBytesSaved old tab b now json n R i := by
  have h : ∀ l : List WsNewB.Item, l.filter (fun _ => true) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [wsNewBytesDelta, wsNewBytesSaved, h]

#print axioms wsNewBytesDelta_all
end Mochi.Foot.Direct

namespace Mochi.Foot.PlainCheckout
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- The paths a client already holds (C31-R-wsnew-delta). It listed each with
the text ids it has, and this base's rows give the ids each file has here;
equal id lists mean equal bytes, because `fileTextsTab` resolves a file as
`ids.mapM R.text`. An entry with no ids on either side is never matched, so a
file the flat path could not resolve is always sent -- never taken for
unchanged. Keyed by the checkout's own path, so the filter is one lookup an
item. -/
def heldPaths (dir : String) (mine : List (List String × Option (List Nat)))
    (rows : FlatBootReuse.Rows) : Std.HashSet String :=
  let srv : Std.HashMap String (List Nat) := rows.foldl (fun m r =>
    match r.2.2 with | some ids => m.insert (pathStr r.2.1) ids | none => m) {}
  mine.foldl (fun s pe =>
    match pe.2, srv[pathStr pe.1]? with
    | some a, some b => if a == b then s.insert (underDir dir pe.1) else s
    | _, _ => s) {}

/-- Every item but a file the client already holds. -/
def keepHeld (held : Std.HashSet String) : WsNewB.Item → Bool
  | .file f _ => !held.contains f
  | _ => true

/-- What the client holds and this base does not. A filtered checkout writes
files but removes none, because an ordinary checkout writes into an empty
directory; a client materialising over a copy of its own workspace would keep a
file this base dropped. These removals are what make the delta a move from one
base to another rather than an overlay. -/
def goneItems (dir : String) (mine : List (List String × Option (List Nat)))
    (rows : FlatBootReuse.Rows) : List WsNewB.Item :=
  let srv : Std.HashSet String := rows.foldl (fun s r => s.insert (pathStr r.2.1)) {}
  mine.filterMap fun pe =>
    if srv.contains (pathStr pe.1) then none else some (.act (.rmtree (underDir dir pe.1)))

/-- The checkout a client already holds most of, built without reading the
files it holds (C31-R-wsnew-delta step 4). `rows` reads every file's text --
`r.2.2.bind (fun ids => ids.mapM R.text)` -- and `bytesDelta` then throws away
the ones the client has. That is where the plan's time goes: the same 4,411
paths cost 1,231 ms of `plan_ms` with production's real contents and 36 ms with
100-byte files, so it is per line, not per path. This builds only what it will
send.

A held file emits just the parent directory, which is what filtering the full
item list leaves behind. That is the same list only when a held file would have
taken the `some lines` arm; `heldPaths` holds a path only when the base's own
row carries ids, so `rowsSkipping_eq` takes that as a hypothesis rather than
assuming it, and the caller discharges it. -/
def rowsSkipping (held : Std.HashSet String) (rs : FlatBootReuse.Rows) (now : Nat) (json : Bool)
    (ws : String) (R : Rd) (i : Nat) (dir : String) (marker : Base) : List WsNewB.Item :=
  let files := rs.filter fun r => !r.2.1.contains ".mochi"
  let texts := fun (r : Nat × List String × Option (List Nat)) => r.2.2.bind (fun ids => ids.mapM R.text)
  let heldAt := fun (r : Nat × List String × Option (List Nat)) => held.contains (underDir dir r.2.1)
  let conflicted := (files.filter fun r => !heldAt r && (texts r).isNone).map (·.2.1)
  let sd := Thunk.mk fun _ => sideData R
  let side := Thunk.mk fun _ => sidesFrom sd.get R
  let v := Thunk.mk fun _ => readView R i
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++
    files.flatMap (fun r =>
      if heldAt r then [.act (mkParent dir r.2.1)]
      else match texts r with
        | some lines => [.act (mkParent dir r.2.1), .file (underDir dir r.2.1) lines]
        | none => (fileActsV side.get v.get dir (r.1,r.2.1)).map .act) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) [])] ++
    (checkoutOut json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

/-- Items that are all actions survive the filter: it only ever drops a file. -/
theorem filter_acts (held : Std.HashSet String) (l : List Action) :
    (l.map WsNewB.Item.act).filter (keepHeld held) = l.map WsNewB.Item.act := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.filter_cons, keepHeld, ih, if_true]

/-- The file items, built skipping what the client holds, are the file items
built in full and then filtered -- provided a held file is one this base can
read, which is what `heldPaths` arranges by holding only paths whose row
carries ids. -/
theorem flatMap_held (held : Std.HashSet String) (R : Rd) (dir : String)
    (side : Nat → List (ChangeId × Bytes)) (v : ReadView) :
    ∀ fs : FlatBootReuse.Rows,
      (∀ r ∈ fs, held.contains (underDir dir r.2.1) = true →
        (r.2.2.bind (fun ids => ids.mapM R.text)).isSome = true) →
      (fs.flatMap fun r =>
        if held.contains (underDir dir r.2.1) then [WsNewB.Item.act (mkParent dir r.2.1)]
        else match r.2.2.bind (fun ids => ids.mapM R.text) with
          | some lines => [WsNewB.Item.act (mkParent dir r.2.1), .file (underDir dir r.2.1) lines]
          | none => (fileActsV side v dir (r.1,r.2.1)).map WsNewB.Item.act)
      = (fs.flatMap fun r =>
          match r.2.2.bind (fun ids => ids.mapM R.text) with
          | some lines => [WsNewB.Item.act (mkParent dir r.2.1), .file (underDir dir r.2.1) lines]
          | none => (fileActsV side v dir (r.1,r.2.1)).map WsNewB.Item.act).filter (keepHeld held)
  | [], _ => rfl
  | r :: fs, h => by
    have ih := flatMap_held held R dir side v fs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hh : held.contains (underDir dir r.2.1) with
    | true =>
      have hs := h r (List.mem_cons_self ..) hh
      cases hb : r.2.2.bind (fun ids => ids.mapM R.text) with
      | none =>
        rw [hb] at hs
        exact absurd hs (by simp)
      | some lines =>
        simp only [List.flatMap_cons, List.filter_append, ih, hb, hh, ↓reduceIte,
          List.filter_cons, keepHeld, List.filter_nil, List.cons_append, List.nil_append]
        simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_true]
    | false =>
      cases hb : r.2.2.bind (fun ids => ids.mapM R.text) with
      | some lines =>
        simp only [List.flatMap_cons, List.filter_append, ih, hb, hh, Bool.false_eq_true,
          ↓reduceIte, List.filter_cons, keepHeld, List.cons_append, List.nil_append]
        simp only [hh, Bool.not_false, ite_true]
      | none =>
        simp only [List.flatMap_cons, List.filter_append, ih, hb, hh, Bool.false_eq_true,
          ↓reduceIte, filter_acts]

/-- The conflicted names agree: a held file is readable, so leaving it out of
the scan changes nothing. Same hypothesis as `flatMap_held`. -/
theorem conflicted_held (held : Std.HashSet String) (R : Rd) (dir : String) :
    ∀ fs : FlatBootReuse.Rows,
      (∀ r ∈ fs, held.contains (underDir dir r.2.1) = true →
        (r.2.2.bind (fun ids => ids.mapM R.text)).isSome = true) →
      (fs.filter (fun r => !held.contains (underDir dir r.2.1) &&
          (r.2.2.bind (fun ids => ids.mapM R.text)).isNone)).map (fun r => r.2.1)
      = ((fs.map (fun r => ((r.1,r.2.1), r.2.2.bind (fun ids => ids.mapM R.text)))).filter
          (fun x => x.2.isNone)).map (fun x => x.1.2)
  | [], _ => rfl
  | a :: as, h => by
    have ihs := conflicted_held held R dir as (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hb : a.2.2.bind (fun ids => ids.mapM R.text) with
    | some lines =>
      simp only [List.filter_cons, List.map_cons, hb, Option.isNone_some, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, ihs]
    | none =>
      cases hh : held.contains (underDir dir a.2.1) with
      | true =>
        have hs := h a (List.mem_cons_self ..) hh
        rw [hb] at hs
        exact absurd hs (by simp)
      | false =>
        simp only [List.filter_cons, List.map_cons, hb, hh, Option.isNone_none, Bool.not_false,
          Bool.and_true, ↓reduceIte, ihs]

/-- Skipping what the client holds gives the same reply as building everything
and filtering it. The hypothesis is what `heldPaths` arranges: a path is held
only when this base's own row carries the ids for it, so a held file is never
the conflicted arm, which is the one case where filtering would keep items this
does not build. -/
theorem rowsSkipping_eq (held : Std.HashSet String) (rs : FlatBootReuse.Rows)
    (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String) (marker : Base)
    (h : ∀ r ∈ rs, held.contains (underDir dir r.2.1) = true →
      (r.2.2.bind (fun ids => ids.mapM R.text)).isSome = true) :
    rowsSkipping held rs now json ws R i dir marker
      = (rows rs now json ws R i dir marker).filter (keepHeld held) := by
  have hfs : ∀ r ∈ rs.filter (fun r => !r.2.1.contains ".mochi"),
      held.contains (underDir dir r.2.1) = true →
      (r.2.2.bind (fun ids => ids.mapM R.text)).isSome = true :=
    fun r hr => h r (List.mem_filter.mp hr).1
  simp only [rowsSkipping, rows, List.filter_append, filter_acts, List.flatMap_map,
    flatMap_held held R dir _ _ _ hfs, conflicted_held held R dir _ hfs,
    List.filter_cons, List.filter_nil, keepHeld, ite_true]
  rfl

/-- The same reply with the files the client already holds filtered out
(C31-R-wsnew-delta). Only the item list is filtered: how each item is built,
and the order they are built in, is the original checkout's. -/
def bytesDelta (keep : WsNewB.Item → Bool) (extra : List WsNewB.Item)
    (old : Option FlatBootReuse.SavedRows)
    (tab : Option TabI) (cache : KeyCache) (b : Bytes) (now : Nat) (json : Bool) (n : String)
    (R : Rd) (i : Nat) : ByteArray :=
  let xs := (items old tab cache now json n R i (wsDir n) (.change i)).filter keep ++ extra
  responseB 200 "application/octet-stream"
    (xs.foldl (fun buf item => item.encB buf)
      (BCodec.encNatB xs.length (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))))

theorem filter_all (l : List WsNewB.Item) : l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem bytesDelta_all (old : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (cache : KeyCache) (b : Bytes) (now : Nat) (json : Bool) (n : String) (R : Rd) (i : Nat) :
    bytesDelta (fun _ => true) [] old tab cache b now json n R i = bytes old tab cache b now json n R i := by
  simp only [bytesDelta, bytes, filter_all, List.append_nil]

/-- A checkout of a numbered change that is main's only head, asked for as the head. -/
def headForm (fr : List Nat) (landed : Nat → Bool) : ReqB → ReqB
  | .agent (.wsNew n (some i) j) inp =>
    if fr == [i] && landed i then .agent (.wsNew n none j) inp else .agent (.wsNew n (some i) j) inp
  | r => r

/-- The reference planner gives both forms one plan, so the compact planner, which is
written for the head form, may answer the numbered one. -/
theorem headForm_plan (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (S : SnapB) :
    planWsF prov rows now R (headForm (readFrontier R) (readMainHas R) req) S =
      planWsF prov rows now R req S := by
  unfold headForm
  split
  · next n i j inp =>
    split
    · next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [planWsF, h.1, h.2, ↓reduceIte]
    · rfl
  · rfl

/-- The checkout planner, with a client manifest to subtract. Keeping every item
is the planner that was there before (`wsDelta_all`), so a request that sends no
manifest is planned and answered exactly as it was. -/
@[noinline] def wsDelta (keep : WsNewB.Item → Bool) (extra : List WsNewB.Item)
    (old : Option FlatBootReuse.SavedRows)
    (tab : Option TabI) (cache : KeyCache) (now : Nat) (rt : Http.Route) (req : Req) (R : Rd) :
    Option (List Action × ByteArray) :=
  let Q := LandTextCache.reader tab (TreeHeadMemo.reader cache R)
  match rt,req with
  | .proto b _,.agent (.wsNew n none json) inp =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match cachedFrontier cache Q with
      | [f] => some ([event now "workspace_new" [("workspace",.str n),("base",(Base.change f).toJ)]],
          bytesDelta keep extra old tab cache b now json n Q f)
      | _ => none
    else none
  | .proto b w,.agent (.wsView n json) inp =>
    Direct.wsNewSaved old tab cache now (.proto b w) (.agent (.wsView n json) inp) Q
  | _,_ => none

/-- Keeping every item is the planner that was there before, so a request that
sends no manifest is planned and answered exactly as it was. -/
theorem wsDelta_all (old : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (cache : KeyCache) (now : Nat) (rt : Http.Route) (req : Req) (R : Rd) :
    wsDelta (fun _ => true) [] old tab cache now rt req R = ws old tab cache now rt req R := by
  simp only [wsDelta, ws, bytesDelta_all]
  rfl

#print axioms filter_acts
#print axioms flatMap_held
#print axioms conflicted_held
#print axioms rowsSkipping_eq
#print axioms filter_all
#print axioms bytesDelta_all
#print axioms wsDelta_all
#print axioms headForm_plan
end Mochi.Foot.PlainCheckout
