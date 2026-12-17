import Mochi.Foot.CheckoutPrefix
import Mochi.Foot.KeyPrefix

/-!
# A local `workspace new` off the flat prefix table (C31-G7-local-mapped-default)

`Direct.checkoutItemsTab` reads the head's live files out of the flat prefix table
instead of flattening each of them, and `Direct.wsNewPrefix` answers a `workspace
new` from it -- but `wsNewPrefix` matches on an `Http.Route` `.proto`, so only the
daemon's protocol route ever reached it. A local `workspace new` went through the
plan's generic arm and flattened each file: measured on a 1,175-landing clone of
production, over 45 minutes at 2.35 GB under a 4 GB cap, against 13 s for
`workspace status` off the same table.

What is here is the local half of `wsNewPrefix`: the command's **actions** rather
than a response body, so a one-shot client can perform them.

`WsNewB.Item.toAct` carries the items to actions, but the items are not the whole
command. `checkoutActs` ends `[event …, .exit exitOk]`, and the event is the one
server-side action in it (`WsNewB.checkoutActs_server`), which the items leave out
(`WsNewB.checkoutItems_toAct` is about `.filter clientSide`). So the actions are
the items' with the event put back where `checkoutActs` has it -- immediately
before the closing exit -- and `checkoutActsTab_eq` says the result is
`checkoutActs` itself, which `runAOnF_wsNew` and `headWorkspace_one` make the
loaded command's own actions.
-/

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- Nothing in `l` satisfies `p`, so everything in it satisfies `!p`. -/
theorem filter_not_of_filter_nil {α : Type} {l : List α} {p : α → Bool}
    (h : l.filter p = []) : l.filter (fun a => !p a) = l := by
  apply List.filter_eq_self.2
  intro a ha
  have hp := List.filter_eq_nil_iff.1 h a ha
  simpa using hp

/-- A list whose only server-side action is the second-to-last one is its own
client-side half with that action put back before the last. -/
theorem split_of_server (L : List Action) (e x : Action)
    (he : serverSide e = true) (hx : serverSide x = false)
    (h : (L ++ [e, x]).filter serverSide = [e]) :
    ((L ++ [e, x]).filter clientSide).dropLast ++ [e, x] = L ++ [e, x] := by
  rw [List.filter_append] at h
  simp only [List.filter_cons, he, hx, Bool.false_eq_true, ↓reduceIte, List.filter_nil] at h
  have hL : L.filter serverSide = [] := by
    have h2 : L.filter serverSide ++ [e] = [] ++ [e] := by simpa using h
    simpa using List.append_cancel_right h2
  have hC : L.filter clientSide = L := filter_not_of_filter_nil hL
  have hce : clientSide e = false := by simp only [clientSide, he, Bool.not_true]
  have hcx : clientSide x = true := by simp only [clientSide, hx, Bool.not_false]
  rw [List.filter_append, hC]
  simp only [List.filter_cons, hce, hcx, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
  rw [List.dropLast_concat]

theorem serverSide_event (now : Nat) (k : String) (f : List (String × Forge.Json.J)) :
    serverSide (event now k f) = true := rfl

theorem serverSide_exit (c : Nat) : serverSide (.exit c) = false := rfl

/-- **`checkoutActs` is its client-side half with the event put back before the
exit.** The half is what the items carry; the event is what they drop. -/
theorem checkoutActs_split (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (marker : Base) :
    ((checkoutActs now json ws st v dir marker).filter clientSide).dropLast ++
        [event now "workspace_new" [("workspace", .str ws), ("base", marker.toJ)], .exit exitOk] =
      checkoutActs now json ws st v dir marker := by
  conv => rw [checkoutActs]
  exact split_of_server _ _ _ (serverSide_event _ _ _) (serverSide_exit _)
    (WsNewB.checkoutActs_server now json ws st v dir marker)

theorem checkoutMark_split (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (marker : Marker) :
    ((checkoutMark now json ws st v dir marker).filter clientSide).dropLast ++
        [event now "workspace_new" [("workspace", .str ws), ("base", marker.toJ)], .exit exitOk] =
      checkoutMark now json ws st v dir marker := by
  conv => rw [checkoutMark]
  exact split_of_server _ _ _ (serverSide_event _ _ _) (serverSide_exit _)
    (WsNewB.checkoutMark_server now json ws st v dir marker)

/-! ## The actions, read from the table -/

/-- The actions of a `workspace new` on change `i`, with the head's live files
read from the flat prefix table rather than flattened one at a time. -/
def checkoutActsTab (tab : Option TabI) (now : Nat) (json : Bool) (ws : String) (R : Rd)
    (i : Nat) (dir : String) (marker : Base) : List Action :=
  ((Direct.checkoutItemsTab tab now json ws R i dir marker).map WsNewB.Item.toAct).dropLast ++
    [event now "workspace_new" [("workspace", .str ws), ("base", marker.toJ)], .exit exitOk]

def checkoutActsTabMark (tab : Option TabI) (now : Nat) (json : Bool) (ws : String) (R : Rd)
    (i : Nat) (dir : String) (marker : Marker) : List Action :=
  ((Direct.checkoutItemsTabMark tab now json ws R i dir marker).map WsNewB.Item.toAct).dropLast ++
    [event now "workspace_new" [("workspace", .str ws), ("base", marker.toJ)], .exit exitOk]

theorem checkoutActsTabMark_ofBase (tab now json ws R i dir marker) :
    checkoutActsTabMark tab now json ws R i dir (.ofBase marker) = checkoutActsTab tab now json ws R i dir marker := rfl

/-- **It is `checkoutActs`**, on the table being one the state's own flattenings
agree with (`Fast.TabIFor`), which is what `Shell.FootRead.flatTab`'s rows
certify. -/
theorem checkoutActsTab_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (now json ws i dir marker) :
    checkoutActsTab tab now json ws R i dir marker =
      checkoutActs now json ws st (st.changeView i) dir marker := by
  rw [checkoutActsTab, Direct.checkoutItemsTab_eq tab I hR ht, Direct.checkoutItemsOnce_eq,
    Direct.checkoutItemsRd_eq I hR, WsNewB.checkoutItems_toAct]
  exact checkoutActs_split now json ws st (st.changeView i) dir marker

theorem checkoutActsTabMark_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (now json ws i dir marker) :
    checkoutActsTabMark tab now json ws R i dir marker =
      checkoutMark now json ws st (st.changeView i) dir marker := by
  rw [checkoutActsTabMark, Direct.checkoutItemsTabMark_eq tab I hR ht, Direct.checkoutItemsOnceMark_eq,
    Direct.checkoutItemsRdMark_eq I hR, WsNewB.checkoutItemsMark_toAct]
  exact checkoutMark_split now json ws st (st.changeView i) dir marker

#print axioms checkoutActsTab_eq

/-! ## The route -/

/-- `workspace new NAME --base head` on a store with one head, answered from the
table: `none` when this is not that command, when the name or the directory
disqualifies it, or when main has more than one head -- in each case the caller
plans the request as before. -/
def wsNewLocal (tab : Option TabI) (R : Rd) (cmd : ACmd) (inp : InputB) : Option (List Action) :=
  match cmd with
  | .wsNew n none json =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match readFrontier R with
      | [f] => some (checkoutActsTab tab inp.now json n R f (wsDir n) (.change f))
      | _ => none
    else none
  | .wsView n json =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match readFrontier R with
      | [f] => some (checkoutActsTabMark tab inp.now json n R f (wsDir n) (viewMarker [f]))
      | _ => none
    else none
  | _ => none

/-- **The actions it gives are the loaded command's own**, so a local client that
performs them does what `mochi workspace new` does on the loaded store. -/
theorem wsNewLocal_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (cmd : ACmd) (inp : InputB)
    (o l : Bytes) (acts : List Action) (h : wsNewLocal tab R cmd inp = some acts) :
    acts = runAOnF cmd inp.toInput o l st := by
  unfold wsNewLocal at h
  split at h
  · next n json =>
    split at h
    · next hc =>
      split at h
      · next f hf =>
        cases h
        have hfr : st.frontier = [f] := (readFrontier_eq hR).symm.trans hf
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hv, hfi⟩, hba⟩ := hc
        have hfi' : inp.toInput.files.isEmpty = true := by
          have hnil : inp.files = [] := by simpa using hfi
          simp [InputB.toInput, hnil]
        have hba' : inp.toInput.base.isEmpty = true := by
          have hs : inp.base.size = 0 := by simpa [ByteArray.isEmpty] using hba
          have hlen : (bl inp.base).length = 0 := by
            simpa only [bl, Array.length_toList, ByteArray.size] using hs
          simp [InputB.toInput, List.eq_nil_of_length_eq_zero hlen]
        rw [WsNewB.runAOnF_wsNew]
        simp only [hv, hfi', hba', Bool.not_true, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte]
        rw [WsNewB.headWorkspace_one inp.toInput json n o l st f hfr]
        exact checkoutActsTab_eq tab I hR ht _ json n f (wsDir n) (.change f)
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · next n json =>
    split at h
    · next hc =>
      split at h
      · next f hf =>
        cases h
        have hfr : st.frontier = [f] := (readFrontier_eq hR).symm.trans hf
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hv, hfi⟩, hba⟩ := hc
        have hfi' : inp.toInput.files.isEmpty = true := by
          have hnil : inp.files = [] := by simpa using hfi
          simp [InputB.toInput, hnil]
        have hba' : inp.toInput.base.isEmpty = true := by
          have hs : inp.base.size = 0 := by simpa [ByteArray.isEmpty] using hba
          have hlen : (bl inp.base).length = 0 := by
            simpa only [bl, Array.length_toList, ByteArray.size] using hs
          simp [InputB.toInput, List.eq_nil_of_length_eq_zero hlen]
        change _ = (if !validWsName n then _ else if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then _ else _)
        simp only [hv, hfi', hba', Bool.not_true, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte]
        simp only [headView, hfr]
        exact checkoutActsTabMark_eq tab I hR ht _ json n f (wsDir n) (viewMarker [f])
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

#print axioms wsNewLocal_eq

end Mochi.Foot
