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
   [("resolved", .arr (done.map .str)), ("open", .arr (still.map .str)),
    ("open_by", .obj (still.map fun id => (id, .arr (((its.find? (·.id == id)).map itemOpenBy).getD [] |>.map .str))))],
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

/-! ## The last row's flags from the reply's own report (C27)

`resolveExtraT` extends the table by the last landing's row with `lastRow`, which
builds the hot index of the state after the landing (`hotRep`) a second time: the
reply that calls the extra has already built that report, for the same change, on
the same state. `runAOnGRKR` passes the extra that report's flags on that branch
(`resolveExtraRF`), and it plans as `runAOnGRK` on every input (`runAOnGRK_eq_R`,
a `csimp` lemma). -/

/-- `extendRows` with the last landing's row given (`fl`). -/
def extendRowsR (st : FState) (m : Nat) (rows : List (ChangeId × List Flag)) (fl : List Flag) :
    List (ChangeId × List Flag) :=
  rows ++ (((mainOf st).drop m).zipIdx m).flatMap fun (i, k) =>
    rowOf i (if k + 1 = (mainOf st).length then fl else stepFlags (storeOf st) (mainOf st) k)

theorem extendRowsR_eq (st : FState) (m : Nat) (rows : List (ChangeId × List Flag)) (fl : List Flag)
    (h : ∀ k, k + 1 = (mainOf st).length → lastRow st k = fl) :
    extendRowsR st m rows fl = extendRows st m rows := by
  unfold extendRowsR extendRows
  congr 1
  apply flatMap_congr'
  intro ⟨i, k⟩ _
  dsimp only
  split
  · rename_i hk; rw [h k hk]
  · rfl

theorem reportDataOnH_state {st2 st : FState} {X : HotIx} {cid : ChangeId} {c : Change R} {r : Report}
    (hr : reportDataOnH st2 X cid = .ok (st, c, r)) : st = st2 := by
  unfold reportDataOnH at hr
  dsimp only at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · cases hr; rfl

/-- The hot report's flags are `lastRow`'s for `main`'s last landing. -/
theorem lastRow_of_hot {st2 st : FState} {cid : ChangeId} {c : Change R} {r : Report}
    (hr : reportDataOnH st2 (HotIx.build st2) cid = .ok (st, c, r)) {k : Nat}
    (hk : k + 1 = (mainOf st2).length) : lastRow st2 k = r.flags := by
  have hlast : (mainOf st2).getLast? = some cid := by
    by_cases hne : (mainOf st2).getLast? = some cid
    · exact hne
    · simp [reportDataOnH, hne] at hr
  have hm : (mainOf st2)[k]? = some cid := by
    rw [List.getLast?_eq_getElem?, show (mainOf st2).length - 1 = k by omega] at hlast
    exact hlast
  unfold lastRow
  rw [hm]
  dsimp only
  unfold hotRep
  rw [hr]

/-- `resolveExtraT` with the last row's flags from the report it is given. -/
def resolveExtraRF (rows : List (ChangeId × List Flag)) (m : Nat) (now : Nat) (ws : String) (ids : List String) :
    Extra :=
  fun st2 _ c r => resolveExtraOf now ws ids (itemsC (extendRowsR st2 m rows r.flags) st2) c

theorem resolveExtraRF_hot (rows : List (ChangeId × List Flag)) (m now : Nat) (w : String) (ids : List String)
    {st2 st : FState} {cid : ChangeId} {c : Change R} {r : Report}
    (hr : reportDataOnH st2 (HotIx.build st2) cid = .ok (st, c, r)) (S : List (Change R)) :
    resolveExtraRF rows m now w ids st S c r = resolveExtraT rows m now w ids st S c r := by
  have e := reportDataOnH_state hr
  subst e
  unfold resolveExtraRF resolveExtraT
  rw [extendRowsR_eq st m rows r.flags (fun k hk => lastRow_of_hot hr hk)]

theorem landReplyOfO_congrX (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId) (extra extra' : Extra)
    (dropped : List (List String × String)) (retry : Bool) (rep : Except String (FState × Change R × Report))
    (hx : ∀ st c r, rep = .ok (st, c, r) → ∀ S, extra' st S c r = extra st S c r) :
    landReplyOfO inp json ws dir cid extra' dropped retry rep =
      landReplyOfO inp json ws dir cid extra dropped retry rep := by
  cases rep with
  | error e => rfl
  | ok v =>
    obtain ⟨st, c, r⟩ := v
    have h := hx st c r rfl
    unfold landReplyOfO
    simp only [h]

/-- `landWithOnHK` with the extra `extraH` on the hot report's branch. -/
def landWithOnHKR (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (extra extraH : Extra)
    (pr : List (List String × Bytes) × List (List String × String)) : List Action :=
  let sa := landStoreOnK o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extraH pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnHKR` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnHKRFolded (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (extra extraH : Extra)
    (pr : List (List String × Bytes) × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnKFolded o l st pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extraH pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

theorem landWithOnHKR_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (extra extraH : Extra)
    (pr : List (List String × Bytes) × List (List String × String))
    (hx : ∀ st2 st' c r, reportDataOnH st2 (HotIx.build st2) cid = .ok (st', c, r) →
      ∀ S, extraH st' S c r = extra st' S c r) :
    landWithOnHKR inp json ws o l st dir ag it rd on cid extra extraH pr =
      landWithOnHK inp json ws o l st dir ag it rd on cid extra pr := by
  unfold landWithOnHKR landWithOnHK
  dsimp only
  split
  · rfl
  · split
    · rename_i st2 heq
      rw [heq]
      dsimp only
      rw [landReplyOfO_congrX inp json ws dir cid extra extraH pr.2 false _ (fun st' c r h => hx st2 st' c r h)]
    · rename_i heq; rw [heq]
    · rename_i heq; rw [heq]

/-- `landCheckedOnHK` with `landWithOnHKR`. -/
def landCheckedOnHKR (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra extraH : Extra) :
    List Action :=
  let pr := p4FilesOn st inp.files on
  let acts := landWithOnHKR inp json ws o l st dir ag it rd on cid extra extraH pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingW st2 (preHint st st2 cid) ag it b inp.files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingW st3 (preHint2 st st3 cid) ag it b inp.files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

theorem landCheckedOnHKR_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra extraH : Extra)
    (hx : ∀ st2 st' c r, reportDataOnH st2 (HotIx.build st2) cid = .ok (st', c, r) →
      ∀ S, extraH st' S c r = extra st' S c r) :
    landCheckedOnHKR inp json ws o l st dir ag it rd b on cid extra extraH =
      landCheckedOnHK inp json ws o l st dir ag it rd b on cid extra := by
  unfold landCheckedOnHKR landCheckedOnHK
  simp only [landWithOnHKR_eq inp json ws o l st dir ag it rd on cid extra extraH _ hx]
  rfl

/-- **The resolve landing with the report's flags is the resolve landing**, on every input. -/
theorem landCheckedOnHKR_resolve (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (gr : List (List String)) fc un mg (rows : List (ChangeId × List Flag)) (m now : Nat) (w : String)
    (ids : List String) :
    landCheckedOnHKR inp json ws o l st dir ag it rd b on cid
        (withBuildReads json gr (withFields inp json fc un mg (resolveExtraT rows m now w ids)))
        (withBuildReads json gr (withFields inp json fc un mg (resolveExtraRF rows m now w ids))) =
      landCheckedOnHK inp json ws o l st dir ag it rd b on cid
        (withBuildReads json gr (withFields inp json fc un mg (resolveExtraT rows m now w ids))) := by
  apply landCheckedOnHKR_eq
  intro st2 st' c r hr S
  have h := resolveExtraRF_hot rows m now w ids hr
  simp only [withBuildReads, withFields, h]

/-- `runAOnGRK` with `resolve`'s last row from its reply's report (`runAOnGRK_eq_R`). -/
def runAOnGRKR (hot : Bool) (rows : List (ChangeId × List Flag)) (cmd : ACmd) (inp : Input) (o l : Thunk Bytes)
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
          landCheckedOnHKR inp json (wsId ws) o l st dir (wsId ws) rit
            (rd ++ gr) b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2
              (resolveExtraT rows (mainOf st).length inp.now (wsId ws) ids)))
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2
              (resolveExtraRF rows (mainOf st).length inp.now (wsId ws) ids)))
    | cmd => runAOnGIK hot (itemsC rows) cmd inp o l st

/-- **`runAOnGRKR` is `runAOnGRK`**, as functions: the compiled planner builds the
post-landing hot index once. -/
@[csimp] theorem runAOnGRK_eq_R : @runAOnGRK = @runAOnGRKR := by
  funext hot rows cmd inp o l st
  unfold runAOnGRK runAOnGRKR
  simp only [landCheckedOnHKR_resolve]

end Mochi.Impl.Agent
