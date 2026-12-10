import Mochi.Hot.PostTab
import Mochi.Hot.ThunkedI
import Mochi.Hot.ItemsC
import Mochi.Hot.Wire

/-!
# C27-P2: `resolve` on the hot paths

`resolve` lands like `land`, and then says which of the named items are still
open on the state its landing made. As written (`runAOnGI`) its reply is
`landReplyOf` on the full store, and that list is `items` of the state after the
landing: the full store with every op's past, a replay of it, and the dropped
edits once per flagged landing (production: 547 s, +6.9 GB).

`runAOnGRK` plans `resolve` with the hot reply (`landCheckedOnHK`, as `land`
does) and the list from the kept table extended by the landing itself
(`resolveExtraT`, `itemsC`). `runAOnGRK_eq`: it is `runAOnGI` with the table's
list, on a store built by `mochi` commands, when the table is the state's
(`TabOK`).

* `landWithOn_congr`: the landing reply calls its extra only on the state the
  landing's store files load to.
* `resolveExtraT_post`: on that state, the table's list is `items`
  (`tabOK_landStore`).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Forge Mochi.Forge.Json

abbrev Extra := FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat

/-! ## The reply looks at its extra only on the state after the landing -/

theorem landReplyOf_congr (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId) {extra extra' : Extra}
    (dropped : List (List String × String)) (retry : Bool) (st : FState) (c : Change R) (r : Report)
    (hx : extra st (storeOf st) c r = extra' st (storeOf st) c r) :
    landReplyOf inp json ws dir cid extra dropped retry (.ok (st, c, r)) =
      landReplyOf inp json ws dir cid extra' dropped retry (.ok (st, c, r)) := by
  simp only [landReplyOf, hx]

theorem landReplyOf_congr_rep (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    {extra extra' : Extra} (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report))
    (hx : ∀ st c r, rep = .ok (st, c, r) → extra st (storeOf st) c r = extra' st (storeOf st) c r) :
    landReplyOf inp json ws dir cid extra dropped retry rep =
      landReplyOf inp json ws dir cid extra' dropped retry rep := by
  cases rep with
  | error e => rfl
  | ok x =>
    obtain ⟨st, c, r⟩ := x
    exact landReplyOf_congr inp json ws dir cid dropped retry st c r (hx st c r rfl)

/-- **`landWithOn` calls its extra only on the state its store actions load to.** -/
theorem landWithOn_congr {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (inp : Input) (json : Bool)
    (ws : String) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    {extra extra' : Extra} (pr : List (List String × Bytes) × List (List String × String))
    (hx : ∀ st2, FState.load ((⟨o, l⟩ : Disk).performAll (landStore o l pr.1 dir ag it rd on cid)).objs
        ((⟨o, l⟩ : Disk).performAll (landStore o l pr.1 dir ag it rd on cid)).log = .ok st2 →
      ∀ c r, extra st2 (storeOf st2) c r = extra' st2 (storeOf st2) c r) :
    landWithOn inp json ws o l st dir ag it rd on cid extra pr =
      landWithOn inp json ws o l st dir ag it rd on cid extra' pr := by
  have hsa := landStoreOn_eq h pr.1 dir ag it rd on cid
  unfold landWithOn
  dsimp only
  split
  · rfl
  · cases ha : afterOn st (landStoreOn o l st pr.1 dir ag it rd on cid) with
    | none =>
      dsimp only
      congr 1
      unfold landReply reportData
      apply landReplyOf_congr_rep
      intro st2 c r hr
      cases hl : FState.load _ _ with
      | error e => rw [hl] at hr; cases hr
      | ok s2 =>
        rw [hl] at hr
        obtain ⟨e1, -, -⟩ := reportDataOn_ok hr
        dsimp only at e1
        subst e1
        rw [hsa] at hl
        exact hx _ hl c r
    | some y =>
      cases y with
      | error e => rfl
      | ok st2 =>
        dsimp only
        congr 1
        apply landReplyOf_congr_rep
        intro st' c r hr
        obtain ⟨e1, -, -⟩ := reportDataOn_ok hr
        dsimp only at e1
        subst e1
        have hl2 := afterOn_load h ha
        rw [hsa] at hl2
        exact hx _ hl2 c r

theorem landCheckedOn_congr {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (inp : Input)
    (json : Bool) (ws dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId)
    (cid : ChangeId) {extra extra' : Extra}
    (hx : ∀ st2, FState.load ((⟨o, l⟩ : Disk).performAll
          (landStore o l (p4FilesOn st inp.files on).1 dir ag it rd on cid)).objs
        ((⟨o, l⟩ : Disk).performAll (landStore o l (p4FilesOn st inp.files on).1 dir ag it rd on cid)).log =
          .ok st2 →
      ∀ c r, extra st2 (storeOf st2) c r = extra' st2 (storeOf st2) c r) :
    landCheckedOn inp json ws o l st dir ag it rd b on cid extra =
      landCheckedOn inp json ws o l st dir ag it rd b on cid extra' := by
  unfold landCheckedOn
  simp only [landWithOn_congr h inp json ws dir ag it rd on cid _ hx]

/-! ## The list of what is still open, from the table -/

/-- `resolveExtra` with the conflicts list given. -/
def resolveExtraOf (now : Nat) (ws : String) (ids : List String) (r : Except String (List Item)) (c : Change R) :
    List Action × List (String × J) × Nat :=
  let its := match r with | .ok its => its | .error _ => []
  let still := ids.filter fun id => its.any fun it => it.id == id && it.isOpen
  let done := ids.filter (· ∉ still)
  ([event now "resolve" [("workspace", .str ws), ("change", .num c.id), ("ids", .arr (ids.map .str)),
      ("resolved", .arr (done.map .str)), ("open", .arr (still.map .str))]],
   [("resolved", .arr (done.map .str)), ("open", .arr (still.map .str))],
   if still.isEmpty then exitOk else exitUnresolved)

theorem resolveExtra_of (now : Nat) (ws : String) (ids : List String) (st : FState) (S : List (Change R))
    (c : Change R) (r : Report) : resolveExtra now ws ids st S c r = resolveExtraOf now ws ids (itemsWith st S) c :=
  rfl

/-- The extra of `resolve`, with the list from the table kept for the first `m`
landings, extended to the state after the landing (`extendRows`). It does not read
the store it is given. -/
def resolveExtraT (rows : List (ChangeId × List Flag)) (m : Nat) (now : Nat) (ws : String) (ids : List String) :
    Extra :=
  fun st2 _ c _ => resolveExtraOf now ws ids (itemsC (extendRows st2 m rows) st2) c

/-- **`resolve` with the hot reply and the table's list is `resolve`** (`landCheckedOn`
with `resolveExtra`), on a store built by `mochi` commands whose table is `rows`. -/
theorem landCheckedOnH_resolve (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {rd0 : Disk}
    (htw : Twin ⟨o, l⟩ rd0) {st : FState} (h : FState.load o l = .ok st) {rows : List (ChangeId × List Flag)}
    (hT : TabOK st rows) (inp : Input) (json : Bool) (ws dir ag it : String) (rd : List (List String)) (b : Base)
    (on : Option ChangeId) (cid : ChangeId) (gr : List (List String)) fc un mg (now : Nat) (w : String)
    (ids : List String) :
    landCheckedOnH inp json ws o l st dir ag it rd b on cid
        (withBuildReads json gr (withFields inp json fc un mg (resolveExtraT rows (mainOf st).length now w ids))) =
      landCheckedOn inp json ws o l st dir ag it rd b on cid
        (withBuildReads json gr (withFields inp json fc un mg (resolveExtra now w ids))) := by
  rw [landCheckedOnH_eq hF hR htw h _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => rfl)]
  apply landCheckedOn_congr h
  intro st2 hl2 c r
  have hT2 := tabOK_landStore hF hR htw h _ dir ag it rd on cid hl2 hT
  have e : itemsC (extendRows st2 (mainOf st).length rows) st2 = itemsWith st2 (storeOf st2) := by
    rw [Mochi.Remote.itemsC_items hT2, itemsWith_eq]
  simp only [withBuildReads, withFields, resolveExtraT, resolveExtra_of, e]

/-! ## The planner -/

/-- `runAOnGIK` with the table's list, and `resolve` on the hot reply with the list
from the table extended by its own landing (`runAOnGRK_eq`). -/
def runAOnGRK (hot : Bool) (rows : List (ChangeId × List Flag)) (cmd : ACmd) (inp : Input) (o l : Thunk Bytes)
    (st : FState) : List Action :=
  if !hot then runAOnGIK hot (itemsC rows) cmd inp o l st else
  let json := cmd.json
    match cmd with
    | .resolve ids ws it rd _ =>
      let dir := wsDir ws
      if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
      match Base.parse inp.base with
      | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
      | some b =>
        let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
        -- a retry first: the conflicts it resolved may be gone
        match priorLanding st (wsId ws) rit b inp.files with
        | some c => retryActs inp json (wsId ws) dir o.get l.get b c (resolveExtra inp.now (wsId ws) ids)
        | none =>
        match itemsC rows st with
        | .error e => failA json e
        | .ok its =>
        match ids.find? fun id => !its.any (·.id == id) with
        | some id => failA json s!"unknown conflict {id} (see mochi conflicts)"
        | none =>
        if !(baseOn st b).2 then
          failA json "main has moved since this workspace was checked out from the head; make a new workspace"
        else
          let rd := rd ++ parseReads inp.reads
          let gr := buildReads inp st (baseOn st b).1 rd
          let fs := fieldStatus st (baseOn st b).1 inp.files
          let us := undecided st (baseOn st b).1 ids
          if !us.isEmpty then failA json (undecidedMsg us) else
          landCheckedOnHK inp json (wsId ws) o l st dir (wsId ws) rit
            (rd ++ gr) b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2
              (resolveExtraT rows (mainOf st).length inp.now (wsId ws) ids)))
    | cmd => runAOnGIK hot (itemsC rows) cmd inp o l st

/-- **The hot `resolve` is `runAOnGI`'s** with the table's list, on a store built by
`mochi` commands (when `hot`) whose kept table is `rows`. -/
theorem runAOnGRK_eq (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {st : FState}
    (h : FState.load o l = .ok st) (hot : Bool) (htw : hot = true → ∃ rd, Twin ⟨o, l⟩ rd)
    {rows : List (ChangeId × List Flag)} (hT : hot = true → TabOK st rows) (cmd : ACmd) (inp : Input) :
    runAOnGRK hot rows cmd inp (Thunk.pure o) (Thunk.pure l) st = runAOnGI hot (itemsC rows) cmd inp o l st := by
  cases hot with
  | false =>
    unfold runAOnGRK
    simp only [Bool.not_false, ↓reduceIte]
    exact runAOnGIK_eq false (its := itemsC rows) cmd inp o l st
  | true =>
    obtain ⟨rd0, htw⟩ := htw rfl
    have hT := hT rfl
    cases cmd with
    | resolve ids ws it rd j =>
      unfold runAOnGRK runAOnGI
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [landCheckedOnHK_eq, landCheckedOnH_resolve hF hR htw h hT]
      rfl
    | _ =>
      simp only [runAOnGRK, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact runAOnGIK_eq true (its := itemsC rows) _ inp o l st

end Mochi.Impl.Agent
