import Mochi.Impl.Agent.RetryR
import Mochi.Hot.ResolveH

/-!
# C27-P3: a retried landing on the hot paths

A retry is answered by `retryActs`: the reply of the landing from the store just
after it (`storePrefix`, the log through its `land` record), rebuilt by
`reportData`, a load of the store and the landing report on the full store (on
the copy of production, 88 s and +8 GB for one retry).

When the landing's `land` record is the end of the log (the usual retry: the
reply was lost just now, nothing landed since), the store just after it is the
snapshot's own store, already loaded. `retryActsH` then replies from the loaded
state as the first reply did (`reportDataOnH`, `landReplyOfO` on the thin store),
with an extra that does not read the store it is given; else it is `retryActs`.
`retryActsH_eq`: on a store built by `mochi` commands (`Twin`) it is `retryActs`,
when the two extras agree on that state.

`retryFixH`: `retryFix` with it; `resolve`'s list of what is still open from the
kept flags table (`itemsC`) when there is one. `retryFixH_eq`: it is `retryFix`.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Forge Mochi.Forge.Json

/-- `retryActs`, from the loaded state when the landing ends the log. -/
def retryActsH (inp : Input) (json : Bool) (ws dir : String) (o l : Bytes) (st : FState) (b : Base) (c : ChangeId)
    (extraH extra : Extra) : List Action :=
  if (storePrefix o l c).2 == l then
    (if json then [] else match b with
      | .change _ => [say s!"change {c} submitted\n", say s!"change {c} landed\n"]
      | .head _ => [say s!"change {c} landed\n"]) ++
    landReplyOfO inp json ws dir c extraH (p4Dropped st (preSt st) inp.files b c) true
      (reportDataOnH st (HotIx.build st) c)
  else retryActs inp json ws dir o l b c extra

theorem storePrefix_end {o l : Bytes} {c : ChangeId} (h : (storePrefix o l c).2 = l) :
    storePrefix o l c = (o, l) := by
  unfold storePrefix at h ⊢
  dsimp only at h ⊢
  split
  · rfl
  · next i hi => rw [hi] at h; simp only at h; rw [h]

theorem reportDataOnH_eq {o l : Bytes} {rd0 : Disk}
    (htw : Twin ⟨o, l⟩ rd0) {st : FState} (h : FState.load o l = .ok st) (c : ChangeId) :
    reportDataOnH st (HotIx.build st) c = reportDataOn st c := by
  have e1 := reportDataH_eq htw c
  unfold reportDataH reportDataF at e1
  simp only at e1
  rw [h] at e1
  dsimp only at e1
  rw [e1]
  exact reportDataOnF_eq_On (d := ⟨o, l⟩) htw h c

/-- **The hot retry is the retry**, on a store built by `mochi` commands, when the
hot extra does not read the store and agrees with the retry's extra on the
snapshot's state. -/
theorem retryActsH_eq (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {rd0 : Disk}
    (htw : Twin ⟨o, l⟩ rd0) {st : FState} (h : FState.load o l = .ok st) (inp : Input) (json : Bool)
    (ws dir : String) (b : Base) (c : ChangeId) (extraH extra : Extra)
    (hxH : ∀ st c r, extraH st (Forge.Thin.storeOfT st) c r = extraH st (storeOf st) c r)
    (hE : ∀ c r, extraH st (storeOf st) c r = extra st (storeOf st) c r) :
    retryActsH inp json ws dir o l st b c extraH extra = retryActs inp json ws dir o l b c extra := by
  unfold retryActsH
  split
  · next hp =>
    have hpre := storePrefix_end (beq_iff_eq.1 hp)
    unfold retryActs
    rw [hpre]
    dsimp only
    congr 1
    unfold landReply reportData
    rw [h]
    dsimp only
    rw [reportDataOnH_eq htw h c]
    have hd : retryDropped inp b c o l = p4Dropped st (preSt st) inp.files b c := by
      unfold retryDropped; rw [h]
    rw [hd]
    cases hr : reportDataOn st c with
    | error e => rfl
    | ok x =>
      obtain ⟨st', c', r⟩ := x
      obtain ⟨h1, h2, h3⟩ := reportDataOn_ok hr
      dsimp only at h1 h2 h3
      subst h1
      rw [landReplyOfO_eq (d := ⟨o, l⟩) htw h h2 h3 r inp json ws dir c extraH hxH _ true]
      exact landReplyOf_congr inp json ws dir c _ true st' c' r (hE c' r)
  · rfl

/-! ## The extras -/

theorem retryFields_thin (inp : Input) (json : Bool) (o l : Bytes) (b : Base) (c : ChangeId)
    (rd : List (List String)) (extra : Extra)
    (hx : ∀ st c r, extra st (Forge.Thin.storeOfT st) c r = extra st (storeOf st) c r) :
    ∀ st c' r, retryFields inp json o l b c rd extra st (Forge.Thin.storeOfT st) c' r =
      retryFields inp json o l b c rd extra st (storeOf st) c' r := by
  intro st c' r
  unfold retryFields
  cases statePre o l c with
  | none => exact hx st c' r
  | some st0 => simp only [withBuildReads, withFields, hx]

/-- `resolve`'s extra with the list from the kept table on the state it is given. -/
def resolveExtraR (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String) (ids : List String) : Extra :=
  fun st2 _ c _ => resolveExtraOf now ws ids (itemsC rows st2) c

theorem retryFields_resolve (inp : Input) (json : Bool) (o l : Bytes) (b : Base) (c : ChangeId)
    (rd : List (List String)) {st : FState} {rows : List (ChangeId × List Flag)} (hT : TabOK st rows)
    (now : Nat) (ws : String) (ids : List String) (c' : Change R) (r : Report) :
    retryFields inp json o l b c rd (resolveExtraR rows now ws ids) st (storeOf st) c' r =
      retryFields inp json o l b c rd (resolveExtra now ws ids) st (storeOf st) c' r := by
  have e : itemsC rows st = itemsWith st (storeOf st) := by
    rw [Mochi.Remote.itemsC_items hT, itemsWith_eq]
  unfold retryFields
  cases statePre o l c with
  | none => simp only [resolveExtraR, resolveExtra_of, e]
  | some st0 => simp only [withBuildReads, withFields, resolveExtraR, resolveExtra_of, e]

/-! ## The retry, on the hot paths -/

/-- `retryFix` with the retry on the hot reply when `hot` (the hot gate), and
`resolve`'s list from the kept table `rows` when there is one (else `resolve`'s
retry as before). -/
def retryFixH (hot : Bool) (rows : Option (List (ChangeId × List Flag))) (cmd : ACmd) (inp : Input)
    (o l : Thunk Bytes) (st : FState) : Option (List Action) :=
  if !hot then retryFix cmd inp o l st else
  let json := cmd.json
  match cmd with
  | .land ws ag it rd _ =>
    let dir := wsDir ws
    if (splitPath dir).contains ".mochi" then none else
    match Base.parse inp.base with
    | none => none
    | some b =>
      (priorLanding st (ag.getD (wsId ws)) it b inp.files).map fun c =>
        let ex := retryFields inp json o.get l.get b c rd fun _ _ _ _ => ([], [], exitOk)
        retryActsH inp json (wsId ws) dir o.get l.get st b c ex ex
  | .resolve ids ws it rd _ =>
    match rows with
    | none => retryFix cmd inp o l st
    | some rows =>
    let dir := wsDir ws
    if (splitPath dir).contains ".mochi" then none else
    match Base.parse inp.base with
    | none => none
    | some b =>
      let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
      (priorLanding st (wsId ws) rit b inp.files).map fun c =>
        retryActsH inp json (wsId ws) dir o.get l.get st b c
          (retryFields inp json o.get l.get b c rd (resolveExtraR rows inp.now (wsId ws) ids))
          (retryFields inp json o.get l.get b c rd (resolveExtra inp.now (wsId ws) ids))
  | _ => none

/-- **The hot retry is `retryFix`'s**, on a store built by `mochi` commands whose
kept table is `rows`. -/
theorem retryFixH_eq (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {st : FState}
    (h : FState.load o l = .ok st) (hot : Bool) (htw : hot = true → ∃ rd, Twin ⟨o, l⟩ rd)
    (rows : Option (List (ChangeId × List Flag)))
    (hT : hot = true → ∀ r, rows = some r → TabOK st r) (cmd : ACmd) (inp : Input) :
    retryFixH hot rows cmd inp (Thunk.pure o) (Thunk.pure l) st =
      retryFix cmd inp (Thunk.pure o) (Thunk.pure l) st := by
  cases hot with
  | false => rfl
  | true =>
    obtain ⟨rd0, htw⟩ := htw rfl
    cases cmd with
    | land ws ag it rd j =>
      simp only [retryFixH, retryFix, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : (splitPath (wsDir ws)).contains ".mochi" = true
      · simp only [hd, ↓reduceIte]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        cases Base.parse inp.base with
        | none => rfl
        | some b =>
          dsimp only
          congr 1
          funext c
          exact retryActsH_eq hF hR htw h _ _ _ _ _ _ _ _
            (retryFields_thin _ _ _ _ _ _ _ _ (fun _ _ _ => rfl)) (fun _ _ => rfl)
    | resolve ids ws it rd j =>
      cases rows with
      | none => rfl
      | some rows =>
        have hT' := hT rfl rows rfl
        simp only [retryFixH, retryFix, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (splitPath (wsDir ws)).contains ".mochi" = true
        · simp only [hd, ↓reduceIte]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          cases Base.parse inp.base with
          | none => rfl
          | some b =>
            dsimp only
            congr 1
            funext c
            exact retryActsH_eq hF hR htw h _ _ _ _ _ _ _ _
              (retryFields_thin _ _ _ _ _ _ _ _ (fun _ _ _ => rfl))
              (fun c' r => retryFields_resolve _ _ _ _ _ _ _ hT' _ _ _ c' r)
    | _ => rfl

end Mochi.Impl.Agent
