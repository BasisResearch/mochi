import Mochi.Remote.PlanBR
import Mochi.Hot.RefreshReads
import Mochi.Hot.RefreshOpen

/-!
# C27-P4: refresh across several heads, with the kept flags table

A refresh whose workspace sits on `main` with more than one head first merges
the heads (`mergeHeadsOn`) and then refreshes onto the merge (`refreshMergeOnH`).
That second step ran `refreshOnFH`, whose clean branch lists the workspace's
open landings with `openOf`, that is `items` on the whole state: a replay of
every landing, +8 GB on production's store, which stopped the daemon at its
memory cap (12:49 and 13:17 on 2026-12-10).

Here the step after the merge reads the list from the daemon's kept table
extended by the merge landing (`refreshMergeOnRK`), on the thin store (`itemsC`).
The table extended by the merge is the merged state's table
(`tabOK_mergeHeads`, as `tabOK_landStore` is for a landing), so the refresh is
the same (`refreshMergeOnRK_eq`), and the daemon's plan with it is `planOnBR`'s
(`planOnBRR_eq`) and so the plan from the head source (`planOnBRR_H`).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli BuiltInv BuiltMain

/-! ## The table after merging the heads -/

/-- After merging the heads, the reference store loads, by a run of the store. -/
theorem ref_mergeHeads {rd : Disk} {cs : Cli.State} (hl : Cli.load rd.objs rd.log = .ok cs) (ag it : String) :
    ∃ cs', (rd.performAll (Cli.run (.mergeHeads ag it) rd.objs rd.log [])).load = .ok cs' ∧
      EStore.Run cs.store cs'.store := by
  simp only [Cli.run, hl]
  split
  · next st' acts hm => exact ⟨st', load_mergeHeads hl hm, BuiltMain.doMergeHeads_run hm⟩
  · rw [quiet_err]; exact ⟨cs, hl, .refl _⟩

/-- **A kept table, extended, is the table of a later state** whose store files are
a twin of a reference disk reached from the earlier one by a run of the store. -/
theorem tabOK_of_run {d rd0 d2 rd2 : Disk} (htw : Twin d rd0) {st : FState}
    (h : FState.load d.objs d.log = .ok st) (t2 : Twin d2 rd2) {st2 : FState}
    (h2 : FState.load d2.objs d2.log = .ok st2) {cs cs2 : Cli.State}
    (hl : Cli.load rd0.objs rd0.log = .ok cs) (hl2 : Cli.load rd2.objs rd2.log = .ok cs2)
    (hr : EStore.Run cs.store cs2.store)
    {rows : List (ChangeId × List Flag)} (hT : TabOK st rows) :
    TabOK st2 (extendRows st2 (mainOf st).length rows) := by
  obtain ⟨cs', hl', hb, -, -, hS, hM⟩ := storeOf_twin htw h
  rw [hl] at hl'
  cases hl'
  obtain ⟨cs2', hl2', hb2, -, -, hS2, hM2⟩ := storeOf_twin t2 h2
  rw [hl2] at hl2'
  cases hl2'
  obtain ⟨⟨T, hT'⟩, ⟨X, hX'⟩⟩ := run_grows hr
  have hT2 : storeOf st2 = storeOf st ++ T := by rw [hS2, hS, hT']
  have hX : mainOf st2 = mainOf st ++ X := by rw [hM2, hM, hX']
  obtain ⟨hinv, hord⟩ := built_inv hb
  have hids : ((storeOf st ++ T).map (·.id)).Nodup := by
    rw [← hT2, hS2]; exact (built_inv hb2).1.ids
  have hcl : ∀ c ∈ storeOf st, ∀ d ∈ c.deps, ∃ c' ∈ storeOf st, c'.id = d := by
    rw [hS]; exact built_depsIn hb
  have hMn : (mainOf st).Nodup := by rw [hM]; exact hinv.main
  have hin : ∀ x ∈ mainOf st, ∃ c ∈ storeOf st, c.id = x := by
    rw [hS, hM]; exact hinv.mainIn
  have hord' : ∀ j (hj : j < (mainOf st).length), ∀ c ∈ storeOf st, c.id = (mainOf st)[j] →
      ∀ d ∈ c.deps, d ∈ (mainOf st).take j := by
    intro j hj c hc hcj d hd
    have hj' : j < cs.store.repo.main.length := by rw [← hM]; exact hj
    have hc' : c ∈ cs.store.repo.store := by rw [← hS]; exact hc
    have hcj' : cs.store.repo.main[j] = c.id := by
      rw [hcj]; simp only [hM]
    have := hord c hc' j hj' hcj' d hd
    rw [hM]; exact this
  refine ⟨replay_twin t2 h2, ?_⟩
  have hm : (mainOf st).length ≤ (mainOf st2).length := by rw [hX]; simp
  apply extendRows_eq t2 h2 hm
  rw [hT2, hX, List.take_left' rfl, flagTab_append hids hcl hMn hin hord']
  exact hT.2

/-- **The kept table, extended by the merge, is the table of the merged state**,
on a store built by `mochi` commands. -/
theorem tabOK_mergeHeads (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {rd0 : Disk}
    (htw : Twin ⟨o, l⟩ rd0) {st : FState} (h : FState.load o l = .ok st) (ag it : String) {st2 : FState}
    (h2 : FState.load ((⟨o, l⟩ : Disk).performAll (mergeHeadsOn st ag it)).objs
      ((⟨o, l⟩ : Disk).performAll (mergeHeadsOn st ag it)).log = .ok st2)
    {rows : List (ChangeId × List Flag)} (hT : TabOK st rows) :
    TabOK st2 (extendRows st2 (mainOf st).length rows) := by
  rw [← run_mergeHeads_on h] at h2
  have t2 := twin_cmd' hF hR htw (.mergeHeads ag it) []
  obtain ⟨cs, hl, -⟩ := storeOf_twin htw h
  obtain ⟨cs2, hl2, hr⟩ := ref_mergeHeads hl ag it
  exact tabOK_of_run htw h t2 h2 hl hl2 hr hT

/-! ## Refresh across several heads, on the table -/

/-- `refreshMergeOnHK` with the merged state's open landings from the kept table
extended by the merge (`refreshMergeOnRK_eq`). -/
def refreshMergeOnRK (rows : List (ChangeId × List Flag))
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (n : ChangeId) : List Action :=
  let a1 := mergeHeadsOn st (wsId ws) "merge heads"
  if !snapAppends a1 then noOut json a1 ++ failA json (errText a1) else
  let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
  match afterOn st a1 with
  | some (.ok st1) => noOut json a1 ++ refreshOnFIK (itemsC (extendRows st1 (mainOf st).length rows)) rep inp json ws
      (Thunk.pure d1.objs) (Thunk.pure d1.log) st1 n (st1.nextChange - 1)
  | some (.error e) => noOut json a1 ++ failA json e
  | none =>
    match FState.load d1.objs d1.log with
    | .error e => noOut json a1 ++ failA json e
    | .ok st1 => noOut json a1 ++ refreshOnFHK rep inp json ws (Thunk.pure d1.objs) (Thunk.pure d1.log) st1 n (st1.nextChange - 1)

/-- Keep the original object bytes lazy when the append-only state update
succeeds. The fallback still performs and loads the same disk actions. -/
def refreshMergeOnRKL (rows : List (ChangeId × List Flag))
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (n : ChangeId) : List Action :=
  let a1 := mergeHeadsOn st (wsId ws) "merge heads"
  if !snapAppends a1 then noOut json a1 ++ failA json (errText a1) else
  let d1 := Thunk.mk fun _ => (⟨o.get, l.get⟩ : Disk).performAll a1
  match afterOn st a1 with
  | some (.ok st1) => noOut json a1 ++ refreshOnFIK (itemsC (extendRows st1 (mainOf st).length rows)) rep inp json ws
      (Thunk.mk fun _ => d1.get.objs) (Thunk.mk fun _ => d1.get.log) st1 n (st1.nextChange - 1)
  | some (.error e) => noOut json a1 ++ failA json e
  | none =>
    match FState.load d1.get.objs d1.get.log with
    | .error e => noOut json a1 ++ failA json e
    | .ok st1 => noOut json a1 ++ refreshOnFHK rep inp json ws
        (Thunk.mk fun _ => d1.get.objs) (Thunk.mk fun _ => d1.get.log) st1 n (st1.nextChange - 1)

@[csimp] theorem refreshMergeOnRK_eq_lazy : @refreshMergeOnRK = @refreshMergeOnRKL := by
  rfl


/-- `refreshActsOnIK (itemsC rows)` with the merge step on the table (`refreshActsOnRK_eq`). -/
def refreshActsOnRK (rows : List (ChangeId × List Flag))
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some (.head _) => failA json "refresh needs a workspace based on a landed change; make a new workspace"
  | some (.change n) =>
    if !st.mainSet.contains n then failA json s!"change {n} has not landed" else
    match st.frontier with
    | [h] => refreshOnFIK (itemsC rows) rep inp json ws o l st n h
    | _ =>
      refreshMergeOnRK rows rep inp json ws o l st n

theorem refreshMergeOnRK_eq (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {rd0 : Disk}
    (htw : Twin ⟨o, l⟩ rd0) {st : FState} (h : FState.load o l = .ok st)
    {rows : List (ChangeId × List Flag)} (hT : TabOK st rows)
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (n : ChangeId) :
    refreshMergeOnRK rows rep inp json ws (Thunk.pure o) (Thunk.pure l) st n =
      refreshMergeOnHK rep inp json ws (Thunk.pure o) (Thunk.pure l) st n := by
  unfold refreshMergeOnRK refreshMergeOnHK
  dsimp only
  split
  · rfl
  · cases ha : afterOn st (mergeHeadsOn st (wsId ws) "merge heads") with
    | none => rfl
    | some r =>
      cases r with
      | error e => rfl
      | ok st1 =>
        dsimp only
        have h1 := afterOn_load h ha
        have hT1 := tabOK_mergeHeads hF hR htw h (wsId ws) "merge heads" h1 hT
        rw [refreshOnFIK_eq, refreshOnFHK_eq, refreshOnFI_eq (Mochi.Remote.itemsC_items hT1)]

theorem refreshActsOnRK_eq (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {rd0 : Disk}
    (htw : Twin ⟨o, l⟩ rd0) {st : FState} (h : FState.load o l = .ok st)
    {rows : List (ChangeId × List Flag)} (hT : TabOK st rows)
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) :
    refreshActsOnRK rows rep inp json ws (Thunk.pure o) (Thunk.pure l) st =
      refreshActsOnIK (itemsC rows) rep inp json ws (Thunk.pure o) (Thunk.pure l) st := by
  unfold refreshActsOnRK refreshActsOnIK
  dsimp only
  by_cases hd : (splitPath (wsDir ws)).contains ".mochi" = true
  · simp only [hd, ↓reduceIte]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    cases Base.parse inp.base with
    | none => rfl
    | some b =>
      cases b with
      | head _ => rfl
      | change n =>
        dsimp only
        by_cases hm : (!st.mainSet.contains n) = true
        · simp only [hm, ↓reduceIte]
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          cases st.frontier with
          | nil => exact refreshMergeOnRK_eq hF hR htw h hT rep inp json ws n
          | cons x t =>
            cases t with
            | nil => rfl
            | cons _ _ => exact refreshMergeOnRK_eq hF hR htw h hT rep inp json ws n

def refreshActsOnRKOpen (rows : List (ChangeId × List Flag))
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some (.head _) => failA json "refresh needs a workspace based on a landed change; make a new workspace"
  | some (.change n) =>
    if !st.mainSet.contains n then failA json s!"change {n} has not landed" else
    match st.frontier with
    | [h] => refreshOnFIKRows rows rep inp json ws o l st n h
    | _ =>
      refreshMergeOnRK rows rep inp json ws o l st n

/-- Refresh observes exactly the workspace's open landing ids. The projection
does not construct rendered file/tree/dropped items that are discarded. -/
@[csimp] theorem refreshActsOnRK_eq_open : @refreshActsOnRK = @refreshActsOnRKOpen := by
  funext rows rep inp json ws o l st
  simp only [refreshActsOnRK, refreshActsOnRKOpen, refreshOnFIKRows_eq,
    refreshOnFIK_eq_shared_reads]


/-- `runAOnGRK` with refresh on the table across several heads (`runAOnGRR_eq`). -/
def runAOnGRR (hot : Bool) (rows : List (ChangeId × List Flag)) (cmd : ACmd) (inp : Input) (o l : Thunk Bytes)
    (st : FState) : List Action :=
  if hot then
    match cmd with
    | .refresh ws j => refreshActsOnRK rows hotRep inp j ws o l st
    | cmd => runAOnGRK hot rows cmd inp o l st
  else runAOnGRK hot rows cmd inp o l st

theorem runAOnGRR_eq (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {st : FState}
    (h : FState.load o l = .ok st) (hot : Bool) (htw : hot = true → ∃ rd, Twin ⟨o, l⟩ rd)
    {rows : List (ChangeId × List Flag)} (hT : hot = true → TabOK st rows) (cmd : ACmd) (inp : Input) :
    runAOnGRR hot rows cmd inp (Thunk.pure o) (Thunk.pure l) st =
      runAOnGRK hot rows cmd inp (Thunk.pure o) (Thunk.pure l) st := by
  cases hot with
  | false => rfl
  | true =>
    obtain ⟨rd0, htw⟩ := htw rfl
    cases cmd with
    | refresh ws j =>
      simp only [runAOnGRR, ↓reduceIte]
      rw [refreshActsOnRK_eq hF hR htw h (hT rfl)]
      simp only [runAOnGRK, runAOnGIK, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    | _ => simp only [runAOnGRR, ↓reduceIte]

end Mochi.Impl.Agent

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def agentOnBRR (prov : Bool) (rows : List (ChangeId × List Flag)) (cmd : ACmd) (inp : Input) (S : SnapB) :
    List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnGRR (prov && hotGate st) rows cmd inp ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st

/-- `planOnBR` with refresh across several heads on the kept table (`planOnBRR_eq`). -/
def planOnBRR (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat) : Req → SnapB → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOnBRR prov rows cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | r, S => planOnBH prov now r S

theorem agentOnBRR_eq (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool) (rows : List (ChangeId × List Flag))
    {S : SnapB} (h : SnapOK S.toSnap) (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → TabOK st rows) (cmd : ACmd) (inp : Input) :
    agentOnBRR prov rows cmd inp S = agentOnBR prov rows cmd inp S := by
  obtain ⟨o, l, s⟩ := S
  cases hs : s with
  | error e => subst hs; rfl
  | ok st =>
    subst hs
    have hl : FState.load o.toList l.toList = .ok st := by
      have := h; simp only [SnapOK, SnapB.toSnap] at this; exact this.symm
    exact runAOnGRR_eq hF hR hl (prov && hotGate st)
      (fun hg => hprov (by simp at hg; exact hg.1)) (hT st rfl) cmd inp

/-- **It is `planOnBR`** on a snapshot of a store built by `mochi` commands whose kept table is `rows`. -/
theorem planOnBRR_eq (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool) (rows : List (ChangeId × List Flag))
    {S : SnapB} (h : SnapOK S.toSnap) (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → TabOK st rows) (now : Nat) (req : Req) :
    planOnBRR prov rows now req S = planOnBR prov rows now req S := by
  cases req with
  | agent cmd inp => simp only [planOnBRR, planOnBR, agentOnBRR_eq hF hR prov rows h hprov hT]
  | _ => rfl

/-- **And so it is the plan from the head source** (`planOnBH`). -/
theorem planOnBRR_H (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool) (rows : List (ChangeId × List Flag))
    {S : SnapB} (h : SnapOK S.toSnap) (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → TabOK st rows) (now : Nat) (req : Req) :
    planOnBRR prov rows now req S = planOnBH prov now req S := by
  rw [planOnBRR_eq hF hR prov rows h hprov hT]
  exact planOnBR_H hF hR prov rows h hprov hT now req

end Mochi.Remote
