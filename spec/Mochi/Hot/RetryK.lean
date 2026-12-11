import Mochi.Impl.Agent.RetryR
import Mochi.Hot.RetryH
import Mochi.Impl.Fast.LoadAppend
import Mochi.Impl.Agent.PreHint

/-!
# C27-P3-D (B): the state before a landing, from the snapshot before it

A retried landing's field report is computed on `statePre`: the store with the
log before the landing's `submit` record, a full load (on the copy of
production, +8 GB). The daemon has that state already: the snapshot before the
landing's batch. When a snapshot `(o0, l0)` loaded as `st0` was extended by a
batch writing objects `xs` and the records `[submit, land c]`, `statePre` of the
result is `st0` with the batch's objects put (`st0.extend xs []`): the log before
the batch is `l0`, and putting objects changes nothing a load of `l0` reads
(`load_append`). `preOf` checks the batch's records (and that `l0` has no
`land c`), else falls back; `preOf_eq`: it is `statePre`, for any batch.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- `statePre` of the store `(o0, l0)` extended by objects `xs` and records `ys`,
from `st0` (the load of `(o0, l0)`); `fb ()` when the batch is not one landing of `c`. -/
def preOf (st0 : FState) (l0 : Bytes) (xs ys : List Bytes) (c : ChangeId) (fb : Unit → Option FState) :
    Option FState :=
  let e := (Record.codec Codec.bytes).enc (.land c)
  match ys with
  | [s, x] =>
    if x == e && s != e && ((readLog l0).findIdx? (· == e)).isNone then (st0.extend xs []).toOption
    else fb ()
  | _ => fb ()

/-- A load reads the log only through its records. -/
theorem load_congr_log (o : Bytes) {l l' : Bytes}
    (h : readRecords Codec.bytes l = readRecords Codec.bytes l') : FState.load o l = FState.load o l' := by
  unfold FState.load; rw [h]

theorem preOf_eq {o0 l0 : Bytes} {st0 : FState} (h0 : FState.load o0 l0 = .ok st0)
    (xs ys : List Bytes) (c : ChangeId) :
    preOf st0 l0 xs ys c (fun _ => statePre (o0 ++ frames xs) (l0 ++ frames ys) c) =
      statePre (o0 ++ frames xs) (l0 ++ frames ys) c := by
  unfold preOf
  split
  · next s x =>
    simp only []
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at hc
      obtain ⟨⟨hx, hs⟩, hn⟩ := hc
      obtain ⟨os, rs, -, -, hrl, -⟩ := load_ok h0
      have hclean : (readFrames l0).2 = [] := by
        unfold readRecords at hrl
        simp only [Prod.mk.injEq] at hrl
        exact List.isEmpty_iff.1 hrl.2
      have hlog : readLog (l0 ++ frames [s, x]) = readLog l0 ++ [s, x] := by
        unfold readLog; rw [readFrames_append_clean _ _ hclean, readFrames_frames]
      unfold statePre
      simp only
      rw [hlog, List.findIdx?_append, hn]
      subst hx
      simp only [List.findIdx?_cons, beq_iff_eq, hs, ite_false, ite_true, Option.none_or,
        Option.map_some, List.findIdx?_nil]
      rw [show 0 + 1 + (readLog l0).length = (readLog l0).length + 1 by omega]
      simp only [List.take_left']
      have hrr : readRecords Codec.bytes (frames (readLog l0)) = readRecords Codec.bytes l0 := by
        unfold readRecords readLog
        rw [readFrames_frames]
        cases hf : readFrames l0 with
        | mk a b => rw [hf] at hclean; simp only at hclean; subst hclean; rfl
      rw [load_congr_log _ hrr]
      have := load_append h0 xs []
      rw [show frames ([] : List Bytes) = [] from rfl, List.append_nil] at this
      rw [this]
    · rfl
  · rfl

/-! ## The retry with the kept state -/

open Mochi.Forge Mochi.Forge.Json

/-- What the daemon keeps of the snapshot before its last landing: its state and
log, and the batch's objects and records. -/
structure PreK where
  st0 : FState
  l0 : Thunk Bytes
  xs : List Bytes
  ys : List Bytes

/-- `kept` describes the store `(o, l)`: it is the load of a store that the
batch extended to `(o, l)`. -/
def PreOK (kept : Option PreK) (o l : Bytes) : Prop :=
  ∀ k, kept = some k → ∃ o0, FState.load o0 k.l0.get = .ok k.st0 ∧ o = o0 ++ frames k.xs ∧ l = k.l0.get ++ frames k.ys

/-- `statePre`, from the kept state when it is the landing's batch. -/
def preK (kept : Option PreK) (o l : Thunk Bytes) (c : ChangeId) : Option FState :=
  match kept with
  | some k => preOf k.st0 k.l0.get k.xs k.ys c (fun _ => statePre o.get l.get c)
  | none => statePre o.get l.get c

theorem preK_eq {kept : Option PreK} {o l : Bytes} (hK : PreOK kept o l) (c : ChangeId) :
    preK kept (Thunk.pure o) (Thunk.pure l) c = statePre o l c := by
  unfold preK
  cases kept with
  | none => rfl
  | some k =>
    obtain ⟨o0, h0, ho, hl⟩ := hK k rfl
    show preOf k.st0 k.l0.get k.xs k.ys c (fun _ => statePre o l c) = statePre o l c
    rw [ho, hl]
    exact preOf_eq h0 k.xs k.ys c

/-- `retryFields` with the state before the landing given (`retryFields_W`). -/
def retryFieldsW (inp : Input) (json : Bool) (pre : Option FState) (b : Base) (rd : List (List String))
    (extra : Extra) : Extra :=
  match pre with
  | none => extra
  | some st0 =>
    let on := (baseOn st0 b).1
    let rd := rd ++ parseReads inp.reads
    let gr := buildReads inp st0 on rd
    let fs := fieldStatus st0 on inp.files
    withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 extra)

theorem retryFields_W (inp : Input) (json : Bool) (o l : Bytes) (b : Base) (c : ChangeId)
    (rd : List (List String)) (extra : Extra) :
    retryFieldsW inp json (statePre o l c) b rd extra = retryFields inp json o l b c rd extra := rfl

/-- `retryFixH` with the state before the landing from `kept` (`retryFixK_eq`). -/
def retryFixK (hot : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (cmd : ACmd)
    (inp : Input) (o l : Thunk Bytes) (st : FState) : Option (List Action) :=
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
        let ex := retryFieldsW inp json (preK kept o l c) b rd fun _ _ _ _ => ([], [], exitOk)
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
        let pre := preK kept o l c
        retryActsH inp json (wsId ws) dir o.get l.get st b c
          (retryFieldsW inp json pre b rd (resolveExtraR rows inp.now (wsId ws) ids))
          (retryFieldsW inp json pre b rd (resolveExtra inp.now (wsId ws) ids))
  | _ => none

/-- **With a kept state that describes the store, it is the hot retry.** -/
theorem retryFixK_eq {kept : Option PreK} {o l : Bytes} (hK : PreOK kept o l) (hot : Bool)
    (rows : Option (List (ChangeId × List Flag))) (cmd : ACmd) (inp : Input) (st : FState) :
    retryFixK hot rows kept cmd inp (Thunk.pure o) (Thunk.pure l) st =
      retryFixH hot rows cmd inp (Thunk.pure o) (Thunk.pure l) st := by
  have hp := preK_eq hK
  unfold retryFixK retryFixH
  simp only [hp, retryFields_W]
  cases hot <;> cases cmd <;> (try cases rows) <;> rfl

/-! ## A P4 retry's check from the kept state (D17 follow-up)

Recognising a retried landing that P4 rewrote needs the state before that
landing (`priorLandingW`, `p4Dropped`), which `preSt` gets by replaying the log.
When the landing is the kept batch's, that state is the kept one (`preHint`,
`priorLandingW_hint`, `p4Dropped_hint`); `retryFixKP` takes it from there, and
`retryFixKP_eq`: whenever the kept state describes the store and `st` is its
load, it is `retryFixK`. -/

/-- The id the log's last record lands (0 when it is not a landing). -/
def lastLand (st : FState) : ChangeId :=
  match st.log.getLast? with
  | some (.land c) => c
  | _ => 0

/-- The state before a landing, for the retry check: from the kept state
(`preHint`, which itself falls back to the replay) or the replay (`preSt`). -/
def preKH (kept : Option PreK) (st : FState) : ChangeId → Option FState :=
  match kept with
  | some k => preHint k.st0 st (lastLand st)
  | none => preSt st

/-- `retryActsH` with the state before the landing from `pre`. -/
def retryActsHW (pre : ChangeId → Option FState) (inp : Input) (json : Bool) (ws dir : String) (o l : Bytes)
    (st : FState) (b : Base) (c : ChangeId) (extraH extra : Extra) : List Action :=
  if (storePrefix o l c).2 == l then
    (if json then [] else match b with
      | .change _ => [say s!"change {c} submitted\n", say s!"change {c} landed\n"]
      | .head _ => [say s!"change {c} landed\n"]) ++
    landReplyOfO inp json ws dir c extraH (p4Dropped st pre inp.files b c) true
      (reportDataOnH st (HotIx.build st) c)
  else retryActs inp json ws dir o l b c extra

def retryFixKP (hot : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (cmd : ACmd)
    (inp : Input) (o l : Thunk Bytes) (st : FState) : Option (List Action) :=
  if !hot then retryFix cmd inp o l st else
  let json := cmd.json
  let pre := preKH kept st
  match cmd with
  | .land ws ag it rd _ =>
    let dir := wsDir ws
    if (splitPath dir).contains ".mochi" then none else
    match Base.parse inp.base with
    | none => none
    | some b =>
      (priorLandingW st pre (ag.getD (wsId ws)) it b inp.files).map fun c =>
        let ex := retryFieldsW inp json (preK kept o l c) b rd fun _ _ _ _ => ([], [], exitOk)
        retryActsHW pre inp json (wsId ws) dir o.get l.get st b c ex ex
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
      (priorLandingW st pre (wsId ws) rit b inp.files).map fun c =>
        let pk := preK kept o l c
        retryActsHW pre inp json (wsId ws) dir o.get l.get st b c
          (retryFieldsW inp json pk b rd (resolveExtraR rows inp.now (wsId ws) ids))
          (retryFieldsW inp json pk b rd (resolveExtra inp.now (wsId ws) ids))
  | _ => none

theorem preKH_ok {kept : Option PreK} {o l : Bytes} {st : FState} (hK : PreOK kept o l)
    (hl : FState.load o l = .ok st) :
    (∀ ag it b files, priorLandingW st (preKH kept st) ag it b files = priorLanding st ag it b files) ∧
    (∀ files b c, p4Dropped st (preKH kept st) files b c = p4Dropped st (preSt st) files b c) := by
  cases kept with
  | none => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  | some k =>
    obtain ⟨o0, h0, ho, hl'⟩ := hK k rfl
    have he : k.st0.extend k.xs k.ys = .ok st := by
      have := load_append h0 k.xs k.ys
      rw [← ho, ← hl', hl] at this; exact this.symm
    exact ⟨fun ag it b files => priorLandingW_hint h0 he _ ag it b files,
      fun files b c => p4Dropped_hint h0 he _ files b c⟩

theorem retryActsHW_eq {pre : ChangeId → Option FState} {st : FState}
    (h : ∀ files b c, p4Dropped st pre files b c = p4Dropped st (preSt st) files b c)
    (inp : Input) (json : Bool) (ws dir : String) (o l : Bytes) (b : Base) (c : ChangeId) (extraH extra : Extra) :
    retryActsHW pre inp json ws dir o l st b c extraH extra = retryActsH inp json ws dir o l st b c extraH extra := by
  unfold retryActsHW retryActsH; rw [h]; rfl

/-- **With a kept state that describes the store, and `st` its load, it is `retryFixK`.** -/
theorem retryFixKP_eq {kept : Option PreK} {o l : Bytes} {st : FState} (hK : PreOK kept o l)
    (hl : FState.load o l = .ok st) (hot : Bool) (rows : Option (List (ChangeId × List Flag)))
    (cmd : ACmd) (inp : Input) :
    retryFixKP hot rows kept cmd inp (Thunk.pure o) (Thunk.pure l) st =
      retryFixK hot rows kept cmd inp (Thunk.pure o) (Thunk.pure l) st := by
  obtain ⟨h1, h2⟩ := preKH_ok hK hl
  unfold retryFixKP retryFixK
  simp only [h1, retryActsHW_eq h2]

end Mochi.Impl.Agent
