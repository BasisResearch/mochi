import Mochi.Impl.Agent.ReplyEffect

/-! # exits_known: every command's exit code is one of the documented six

C27-R-spec-family, A's companion. `docs/agent-workflow.md` documents six exit codes and
agents branch on them; nothing said the planner only ever reports those. This says it of
`runAOn`, the whole command (S0a), and says the stronger thing while it is at it: the
command reports an exit **at all**, so `exitOf` is never `none` on a real command.

The shape that makes it go through is `ExitSet`, an existential rather than a conditional.
An earlier attempt stated it as "if it reports an exit then the exit is known", which does
not compose: a prefix's exit matters only when the suffix sets none, so `A ++ B` needed a
fact about `A` that is false in general. `ExitSet B → ExitSet (A ++ B)` is unconditional,
which is what every wrapper needs -- a batch in front of a reply cannot change the reply's
exit (`exitOf_append`).

Being one of the six is `knownExit`, named against the documented constants rather than
`n ≤ 5`, with `knownExit_iff_le` bridging to the arithmetic the `max`-combined reply exit
is proved through. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- The six documented exit codes (docs/agent-workflow.md). -/
def knownExit (n : Nat) : Bool :=
  n == exitOk || n == exitFailed || n == exitUsage || n == exitFlagged
    || n == exitOpen || n == exitUnresolved

theorem knownExit_iff_le (n : Nat) : knownExit n = true ↔ n ≤ 5 := by
  unfold knownExit exitOk exitFailed exitUsage exitFlagged exitOpen exitUnresolved
  constructor
  · intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h; omega
  · intro h
    match n, h with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl

/-- **The command reported an exit, and it is one of the six.** Stronger than "known if
any": every path of every command sets a code, so `exitOf` is never `none`. -/
def ExitSet (acts : List Action) : Prop := ∃ k, exitOf acts = some k ∧ k ≤ 5

theorem ite_le5 {c : Prop} [Decidable c] {a b : Nat} (ha : a ≤ 5) (hb : b ≤ 5) :
    (if c then a else b) ≤ 5 := by
  by_cases h : c <;> simp [h, ha, hb]

theorem landExit_le (r : Report) : landExit r ≤ 5 := by
  unfold landExit; exact ite_le5 (by decide) (by decide)

/-- `exitOf` over a concatenation: the right side decides if it sets an exit, else the
left. The one fact every wrapper needs -- a batch in front of a reply cannot change the
reply's exit. -/
theorem foldExit_eq : ∀ (B : List Action) (a : Option Nat),
    B.foldl (fun r x => match x with | .exit n => some n | _ => r) a
      = (match B.foldl (fun r x => match x with | .exit n => some n | _ => r) none with
         | some k => some k | none => a) := by
  intro B
  induction B with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    match x with
    | .exit m =>
      simp only [List.foldl_cons]
      rw [ih (some m)]
      cases xs.foldl (fun r x => match x with | .exit n => some n | _ => r) none <;> rfl
    | .out _ | .err _ | .mkdir _ | .append _ _ | .write _ _ | .appendAfter _ _ | .rmtree _ =>
      simp only [List.foldl_cons]
      exact ih a

theorem exitOf_append (A B : List Action) :
    exitOf (A ++ B) = (match exitOf B with | some k => some k | none => exitOf A) := by
  simp only [exitOf, List.foldl_append]
  exact foldExit_eq B _

/-- A suffix that sets no exit leaves the whole list's exit the prefix's: the mode
change a landing adds (C27-R-modes-land) keeps the landing's reply code. -/
theorem exitSet_append_left {A B : List Action} (hA : ExitSet A) (hB : exitOf B = none) :
    ExitSet (A ++ B) := by
  obtain ⟨k, hk, hle⟩ := hA
  exact ⟨k, by rw [exitOf_append, hB, hk], hle⟩

/-- A suffix that sets an exit fixes the whole list's exit. -/
theorem exitSet_append {A B : List Action} (hB : ExitSet B) : ExitSet (A ++ B) := by
  obtain ⟨k, hk, hle⟩ := hB
  exact ⟨k, by rw [exitOf_append, hk], hle⟩

theorem exitSet_exit {A : List Action} {k : Nat} (h : k ≤ 5) : ExitSet (A ++ [.exit k]) :=
  ⟨k, by simp [exitOf, List.foldl_append], h⟩

theorem exitSet_failA (json : Bool) (msg : String) : ExitSet (failA json msg) :=
  ⟨exitFailed, by cases json <;> simp [failA, exitOf], by decide⟩

theorem exitSet_checkoutActs (now : Nat) (json : Bool) (ws : String) (st : FState)
    (v : FView) (dir : String) (marker : Base) :
    ExitSet (checkoutActs now json ws st v dir marker) :=
  ⟨exitOk, exitOf_checkoutActs now json ws st v dir marker, by decide⟩

theorem exitSet_conflictsActs (json : Bool) (st : FState) : ExitSet (conflictsActs json st) := by
  unfold conflictsActs
  dsimp only
  split
  · exact exitSet_failA _ _
  · refine exitSet_exit ?_
    exact ite_le5 (by decide) (by decide)

theorem exitSet_obligationsActs (json : Bool) (st : FState) : ExitSet (obligationsActs json st) := by
  unfold obligationsActs
  dsimp only
  refine exitSet_exit ?_
  exact ite_le5 (by decide) (by decide)

theorem exitSet_statusActs (json : Bool) (ws : String) (inp : Input) (st : FState) :
    ExitSet (statusActs json ws inp st) := by
  unfold statusActs
  dsimp only
  split
  · exact exitSet_failA _ _
  · exact exitSet_failA _ _
  · split
    · exact exitSet_failA _ _
    · refine exitSet_exit ?_
      decide

/-- The marker-general checkout a read-only view uses (C31-G7-head-view): it ends
in the same `.exit exitOk`, the marker having nothing to do with it. -/
theorem exitSet_checkoutMark (now : Nat) (json : Bool) (ws : String) (st : FState)
    (v : FView) (dir : String) (m : Marker) : ExitSet (checkoutMark now json ws st v dir m) :=
  ⟨exitOk, by simp [checkoutMark, exitOf, List.foldl_append], by decide⟩

/-- A view reports `exitOk` or a refusal, never anything else. -/
theorem exitSet_headView (inp : Input) (json : Bool) (nm : String)
    (o l : Bytes) (st : FState) : ExitSet (headView inp json nm o l st) := by
  unfold headView
  split
  · exact exitSet_checkoutMark _ _ _ _ _ _ _
  · dsimp only
    split
    · exact exitSet_failA _ _
    · split
      · exact exitSet_failA _ _
      · exact exitSet_checkoutMark _ _ _ _ _ _ _

theorem exitSet_headWorkspace (inp : Input) (json : Bool) (nm : String)
    (o l : Bytes) (st : FState) : ExitSet (headWorkspace inp json nm o l st) := by
  unfold headWorkspace
  split
  · exact exitSet_checkoutActs _ _ _ _ _ _ _
  · dsimp only
    split
    · exact exitSet_failA _ _
    · split
      · exact exitSet_failA _ _
      · simp only [mergeThen, exitOf_checkoutActs, beq_self_eq_true, ↓reduceIte]
        exact exitSet_append (exitSet_checkoutActs _ _ _ _ _ _ _)

theorem exitSet_noteWith (inp : Input) (json : Bool) (o l : Bytes)
    (a kind ob : String) (want : Option String) :
    ExitSet (noteWith inp json o l a kind ob want) := by
  unfold noteWith
  dsimp only
  generalize (if kind = "claim" then claimIntent ob else releaseIntent ob) = intent
  split
  · exact exitSet_failA _ _
  · split
    · exact exitSet_failA _ _
    · split
      · exact exitSet_failA _ _
      · exact ⟨exitOk, exitOf_append_exit3 _ _ _ _, by decide⟩

theorem exitSet_claimActs (inp : Input) (json : Bool) (o l : Bytes) (st : FState)
    (ob a : String) : ExitSet (claimActs inp json o l st ob a) := by
  unfold claimActs
  split
  · exact exitSet_failA _ _
  · split
    · exact ⟨exitOk, by simp [exitOf], by decide⟩
    · exact exitSet_failA _ _
  · exact exitSet_noteWith _ _ _ _ _ _ _ _

theorem exitSet_releaseActs (inp : Input) (json : Bool) (o l : Bytes) (st : FState)
    (ob a : String) : ExitSet (releaseActs inp json o l st ob a) := by
  unfold releaseActs
  split
  · split
    · exact exitSet_noteWith _ _ _ _ _ _ _ _
    · exact exitSet_failA _ _
  · exact exitSet_failA _ _
  · exact exitSet_failA _ _

/-- The extras `runAOn` actually passes all report a documented code: the base one is
`exitOk`, `withBuildReads` passes its inner code through, `withFields` maxes it with a
flag, and `resolve`'s reports `exitOk` or `exitUnresolved`. -/
def ExtraKnown (extra : FState → List (Change R) → Change R → Report →
    List Action × List (String × Forge.Json.J) × Nat) : Prop :=
  ∀ st S c r, ((extra st S c r).2.2) ≤ 5

theorem extraKnown_base : ExtraKnown (fun _ _ _ _ => ([], [], exitOk)) :=
  fun _ _ _ _ => by simp [exitOk]

theorem extraKnown_withBuildReads (json : Bool) (gr : List (List String))
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat} (h : ExtraKnown extra) :
    ExtraKnown (withBuildReads json gr extra) :=
  fun st S c r => h st S c r

theorem extraKnown_withFields (inp : Input) (json : Bool)
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat} (h : ExtraKnown extra) :
    ExtraKnown (withFields inp json fc un mg extra) :=
  fun st S c r => Nat.max_le.2 ⟨h st S c r, ite_le5 (by decide) (by decide)⟩

theorem extraKnown_resolveExtra (now : Nat) (ws : String) (ids : List String) :
    ExtraKnown (resolveExtra now ws ids) :=
  fun _ _ _ _ => ite_le5 (by decide) (by decide)

theorem exitSet_landReplyOf (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat}
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) (hx : ExtraKnown extra) :
    ExitSet (landReplyOf inp json ws dir cid extra dropped retry rep) := by
  unfold landReplyOf
  split
  · exact exitSet_failA _ _
  · dsimp only
    simp only [← List.append_assoc]
    refine exitSet_exit ?_
    exact Nat.max_le.2 ⟨Nat.max_le.2 ⟨Nat.max_le.2 ⟨Nat.max_le.2 ⟨landExit_le _, hx _ _ _ _⟩,
      ite_le5 (by decide) (by decide)⟩, ite_le5 (by decide) (by decide)⟩,
      ite_le5 (by decide) (by decide)⟩

theorem exitSet_landWith (inp : Input) (json : Bool) (ws : String) (o l : Bytes)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat} (hx : ExtraKnown extra) :
    ExitSet (landWith inp json ws o l dir ag it rd on cid extra) := by
  unfold landWith
  dsimp only
  split
  · exact exitSet_append (exitSet_failA _ _)
  · exact exitSet_append (exitSet_landReplyOf _ _ _ _ _ _ _ _ hx)

theorem exitSet_landChecked (inp : Input) (json : Bool) (ws : String) (o l : Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String)) (b : Base)
    (on : Option ChangeId) (cid : ChangeId)
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat} (hx : ExtraKnown extra) :
    ExitSet (landChecked inp json ws o l st dir ag it rd b on cid extra) := by
  unfold landChecked
  dsimp only
  repeat' split
  all_goals
    first
      | exact exitSet_failA _ _
      | exact exitSet_landWith _ _ _ _ _ _ _ _ _ _ _ hx
      | exact exitSet_append_left (exitSet_landWith _ _ _ _ _ _ _ _ _ _ _ hx)
          (exitOf_modeStep _ _ _ _ _)
      | simpa using exitSet_landWith _ _ _ _ _ _ _ _ _ _ _ hx

theorem exitSet_retryActs (inp : Input) (json : Bool) (ws dir : String) (o l : Bytes)
    (b : Base) (c : ChangeId)
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat} (hx : ExtraKnown extra) :
    ExitSet (retryActs inp json ws dir o l b c extra) := by
  unfold retryActs
  dsimp only
  exact exitSet_append (exitSet_landReplyOf _ _ _ _ _ _ _ _ hx)

theorem exitSet_refuseOpen (json : Bool) (ws : String) (cs : List (Nat × List String)) :
    ExitSet (refuseOpen json ws cs) :=
  ⟨exitOpen, by cases json <;> simp [refuseOpen, exitOf], by decide⟩

theorem exitSet_mergeThen (json : Bool) (a1 r : List Action) (h : ExitSet r) :
    ExitSet (mergeThen json a1 r) := by
  unfold mergeThen
  split
  · exact exitSet_append h
  · exact h

set_option maxHeartbeats 1000000 in
theorem exitSet_refreshOn (inp : Input) (json : Bool) (ws : String) (o l : Bytes)
    (st : FState) (n h : ChangeId) : ExitSet (refreshOn inp json ws o l st n h) := by
  unfold refreshOn conflictedOn
  dsimp only
  split
  · split
    · split
      · exact exitSet_refuseOpen _ _ _
      · exact exitSet_failA _ _
    · split
      · exact exitSet_failA _ _
      · exact exitSet_append ⟨exitOk, by simp [exitOf], by decide⟩
  · split
    · exact exitSet_failA _ _
    · split
      · exact exitSet_failA _ _
      · split
        · refine exitSet_exit ?_
          decide
        · split
          · exact exitSet_failA _ _
          · exact exitSet_append ⟨exitOk, by simp [exitOf], by decide⟩

theorem exitSet_refreshActs (inp : Input) (json : Bool) (ws : String) (o l : Bytes)
    (st : FState) : ExitSet (refreshActs inp json ws o l st) := by
  unfold refreshActs
  dsimp only
  split
  · exact exitSet_failA _ _
  · split
    · exact exitSet_failA _ _
    · exact exitSet_failA _ _
    · split
      · exact exitSet_failA _ _
      · split
        · exact exitSet_refreshOn _ _ _ _ _ _ _ _
        · split
          · exact exitSet_failA _ _
          · split
            · exact exitSet_failA _ _
            · exact exitSet_mergeThen _ _ _ (exitSet_refreshOn _ _ _ _ _ _ _ _)

/-- Nothing is outside `exits_known` any more. `refresh` was the last one: its walk is
now `exitSet_refreshOn` and `exitSet_refreshActs`, and every code it can report was always
a known constant -- `refuseOpen` is `exitOpen`, its five refusals are `failA`, its two
success paths `exitOk`, its conflict reply `exitFlagged`. Kept as an empty list rather
than deleted so the shape stays available if a new command arrives unproved. -/
def ACmd.exitUnproved : ACmd → Bool
  | _ => false

/-- **exits_known: every command reports one of the six documented exit codes.** Stated
over `runAOn`, the whole command, and with `ExitSet` rather than a conditional, so it also
says the command reports an exit at all. -/
theorem exits_known (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState)
    (hu : ACmd.exitUnproved cmd = false) :
    ∃ n, exitOf (runAOn cmd inp o l st) = some n ∧ knownExit n = true := by
  have main : ExitSet (runAOn cmd inp o l st) := by
    cases cmd with
    | conflicts j => exact exitSet_conflictsActs _ _
    | obligations j => exact exitSet_obligationsActs _ _
    | status ws j => exact exitSet_statusActs _ _ _ _
    | claim ob ws j => exact exitSet_claimActs _ _ _ _ _ _ _
    | release ob ws j => exact exitSet_releaseActs _ _ _ _ _ _ _
    | refresh ws j => exact exitSet_refreshActs _ _ _ _ _ _
    | wsRm n j =>
      simp only [runAOn]
      split
      · exact exitSet_failA _ _
      · split
        · exact exitSet_failA _ _
        · exact ⟨exitOk, by simp [exitOf], by decide⟩
    | wsNew n at_ j =>
      simp only [runAOn]
      split
      · exact exitSet_failA _ _
      · split
        · exact exitSet_failA _ _
        · split
          · split
            · exact exitSet_checkoutActs _ _ _ _ _ _ _
            · exact exitSet_failA _ _
          · exact exitSet_headWorkspace _ _ _ _ _ _
    | wsView n j =>
      simp only [runAOn]
      split
      · exact exitSet_failA _ _
      · split
        · exact exitSet_failA _ _
        · exact exitSet_headView _ _ _ _ _ _
    | land ws ag it rd j =>
      simp only [runAOn]
      split
      · exact exitSet_failA _ _
      · split
        · exact exitSet_failA _ _
        · split
          · exact exitSet_retryActs _ _ _ _ _ _ _ _ extraKnown_base
          · split
            · exact exitSet_failA _ _
            · split
              · exact exitSet_failA _ _
              · exact exitSet_landChecked _ _ _ _ _ _ _ _ _ _ _ _ _
                  (extraKnown_withBuildReads _ _ (extraKnown_withFields _ _ _ _ _ extraKnown_base))
    | resolve ids ws it rd j =>
      simp only [runAOn]
      split
      · exact exitSet_failA _ _
      · split
        · exact exitSet_failA _ _
        · split
          · exact exitSet_retryActs _ _ _ _ _ _ _ _ (extraKnown_resolveExtra _ _ _)
          · split
            · exact exitSet_failA _ _
            · split
              · exact exitSet_failA _ _
              · split
                · exact exitSet_failA _ _
                · split
                  · exact exitSet_failA _ _
                  · exact exitSet_landChecked _ _ _ _ _ _ _ _ _ _ _ _ _
                      (extraKnown_withBuildReads _ _ (extraKnown_withFields _ _ _ _ _
                        (extraKnown_resolveExtra _ _ _)))
  obtain ⟨k, hk, hle⟩ := main
  exact ⟨k, hk, (knownExit_iff_le k).2 hle⟩

/-! ## Towards A for `land`

`land` is excluded from `refusal_has_no_effect` under `ACmd.refusalUnproved`. These are the
refusal paths that ARE settled -- the ones where `landStore`'s guard fires, which is the only
place a refused `land` could have put a batch in the reply. What is still open is NOT the
command-level assembly, which is what that note used to claim: it is one store-level
obligation, recorded with the def. -/

/-- `noOut` only drops actions, so it cannot introduce an effect. -/
theorem noOut_replyOnly {acts : List Action} (json : Bool) (h : acts.all replyOnly = true) :
    (noOut json acts).all replyOnly = true := by
  unfold noOut
  cases json
  · simpa using h
  · simp only [ite_true]
    refine List.all_eq_true.2 fun a ha => ?_
    exact List.all_eq_true.1 h a (List.mem_filter.1 ha).1

/-- **A failing snapshot run is the reply alone.** Stronger than
`run_snapshot_appends_or_none`, which only said it has no store append: the three paths
that are not a successful `doSnapshot` are each a single `.err`, so they touch nothing. -/
theorem run_snapshot_replyOnly_or_batch (dir : String) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) (o l : Bytes) (files : List (List String × Bytes)) :
    snapAppends (Fast.run (.snapshot dir on ag it rd) o l files) = true
      ∨ (Fast.run (.snapshot dir on ag it rd) o l files).all replyOnly = true := by
  unfold Fast.run
  dsimp only
  split
  · exact Or.inr rfl
  · split
    · exact Or.inr rfl
    · split
      · exact Or.inl (doSnapshot_acts (by assumption))
      · exact Or.inr rfl

/-- The same of the whole `landStore`: when its guard fires, the batch it would have put
in the reply is the reply alone. -/
theorem landStore_refusal_replyOnly (o l : Bytes) (files : List (List String × Bytes))
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (hg : snapAppends ((landStore o l files dir ag it rd on cid).take 3) = false) :
    (landStore o l files dir ag it rd on cid).all replyOnly = true := by
  unfold landStore at hg ⊢
  dsimp only at hg ⊢
  by_cases hq : snapAppends (Fast.run (.snapshot dir on ag it rd) o l files) = true
  · obtain ⟨x, y, z, he⟩ := snapAppends_eq hq
    rw [hq] at hg
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg
    rw [he] at hg
    simp [snapAppends] at hg
  · have hf : snapAppends (Fast.run (.snapshot dir on ag it rd) o l files) = false := by
      simpa using hq
    rw [hf]
    simp only [Bool.not_false, ↓reduceIte]
    rcases run_snapshot_replyOnly_or_batch dir on ag it rd o l files with hs | hn
    · exact absurd hs (by rw [hf]; simp)
    · exact hn

#print axioms knownExit_iff_le
#print axioms exitOf_append
#print axioms exitSet_landReplyOf
#print axioms exitSet_landChecked
#print axioms noOut_replyOnly
#print axioms run_snapshot_replyOnly_or_batch
#print axioms landStore_refusal_replyOnly
#print axioms exitSet_refreshOn
#print axioms exitSet_refreshActs
#print axioms exits_known
end Mochi.Impl.Agent
