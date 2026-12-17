import Mochi.Impl.Agent.ExitsKnown
import Mochi.Impl.Fast.LandMainLast

/-! # A for `land`: the planner half

C27-R-spec-family. `land` is the last command excluded from `refusal_has_no_effect`, and
after the store half (`Impl/Fast/LandMainLast.lean`) this is the planner side of what is
left. Both of `landWithP`'s real branches are covered here:

* the guard fires -- `landStore_refusal_replyOnly` says the whole thing is the reply
  alone, so there is nothing to commit;
* the guard passes -- the reply got a report, and a land reply that got a report can only
  say `exitOk` or `exitFlagged` (`landReplyOf_ok_exitOkFlagged`), because every component
  of its `max` is one of those and `land`'s own extras report `exitOk`. A's hypothesis,
  that the exit is a `refusalCode`, therefore cannot hold there.

`land_refusal_no_effect_of_report` carries ONE hypothesis, that the report does not error.
That is not an assumption about the planner: `LandMainLast.lean` proves the store fact
behind it. The link still missing between the two is the bridge from `landStore`'s
ACTIONS to the FRAMES `load_append` is stated over -- `load_of_snapAppends` here is the
first half of it (a batch exists only if the store loaded). -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- **A snapshot batch exists only if the store loaded.** `runAOn` is handed `st` and the
bytes `o`/`l` independently, with nothing tying them together, so the store-level steps of
land's A need this bridge: if the batch is there at all, `o`/`l` really do load. The three
paths that are not a successful `doSnapshot` are each a single `.err`, and `snapAppends`
is false of those. -/
theorem load_of_snapAppends {dir : String} {on : Option ChangeId} {ag it : String}
    {rd : List (List String)} {o l : Bytes} {files : List (List String × Bytes)}
    (h : snapAppends (Fast.run (.snapshot dir on ag it rd) o l files) = true) :
    ∃ st, FState.load o l = .ok st := by
  unfold Fast.run at h
  dsimp only at h
  split at h
  · simp [snapAppends] at h
  · next st hload => exact ⟨st, hload⟩



/-- `land`'s replies can only report success or a flag: every component of the reply's
`max` is `exitOk` or `exitFlagged`, and `land`'s own extras report `exitOk`. So A's
hypothesis -- that the exit is a `refusalCode` -- is vacuous on those paths. -/
def OkFlagged (n : Nat) : Prop := n = exitOk ∨ n = exitFlagged

theorem okFlagged_max {a b : Nat} (ha : OkFlagged a) (hb : OkFlagged b) :
    OkFlagged (max a b) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    subst ha <;> subst hb <;> simp [OkFlagged, exitOk, exitFlagged]

theorem okFlagged_ite {c : Prop} [Decidable c] {a b : Nat}
    (ha : OkFlagged a) (hb : OkFlagged b) : OkFlagged (if c then a else b) := by
  by_cases h : c <;> simp [h, ha, hb]

theorem not_refusalCode_of_okFlagged {n : Nat} (h : OkFlagged n) : refusalCode n = false := by
  rcases h with h | h <;> subst h <;> decide

theorem landExit_okFlagged (r : Report) : OkFlagged (landExit r) := by
  unfold landExit
  exact okFlagged_ite (Or.inl rfl) (Or.inr rfl)

def ExtraOkFlagged (extra : FState → List (Change R) → Change R → Report →
    List Action × List (String × Forge.Json.J) × Nat) : Prop :=
  ∀ st S c r, OkFlagged ((extra st S c r).2.2)

theorem extraOkFlagged_base : ExtraOkFlagged (fun _ _ _ _ => ([], [], exitOk)) :=
  fun _ _ _ _ => Or.inl rfl

theorem extraOkFlagged_withBuildReads (json : Bool) (gr : List (List String))
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat} (h : ExtraOkFlagged extra) :
    ExtraOkFlagged (withBuildReads json gr extra) :=
  fun st S c r => h st S c r

theorem extraOkFlagged_withFields (inp : Input) (json : Bool)
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat} (h : ExtraOkFlagged extra) :
    ExtraOkFlagged (withFields inp json fc un mg extra) :=
  fun st S c r => okFlagged_max (h st S c r) (okFlagged_ite (Or.inl rfl) (Or.inr rfl))



/-- The exit a list reports is a success or a flag. Composes over `++` the same way
`ExitSet` does, which is what carries it through the batch in front of a reply. -/
def ExitOkFlagged (acts : List Action) : Prop := ∃ k, exitOf acts = some k ∧ OkFlagged k

theorem exitOkFlagged_append {A B : List Action} (hB : ExitOkFlagged B) :
    ExitOkFlagged (A ++ B) := by
  obtain ⟨k, hk, ho⟩ := hB
  exact ⟨k, by rw [exitOf_append, hk], ho⟩

theorem exitOkFlagged_exit {A : List Action} {k : Nat} (h : OkFlagged k) :
    ExitOkFlagged (A ++ [.exit k]) :=
  ⟨k, by simp [exitOf, List.foldl_append], h⟩

/-- **A land reply that got a report only ever says success or flagged.** Every component
of its `max` is `exitOk` or `exitFlagged` and `land`'s extras report `exitOk`, so A's
hypothesis -- a `refusalCode` exit -- cannot hold here. This is what makes the success
paths of `land` vacuous for A rather than something to prove. -/
theorem landReplyOf_ok_exitOkFlagged (inp : Input) (json : Bool) (ws dir : String)
    (cid : ChangeId)
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat}
    (dropped : List (List String × String)) (retry : Bool)
    (st : FState) (c : Change R) (r : Report) (hx : ExtraOkFlagged extra) :
    ExitOkFlagged (landReplyOf inp json ws dir cid extra dropped retry (.ok (st, c, r))) := by
  unfold landReplyOf
  dsimp only
  simp only [← List.append_assoc]
  refine exitOkFlagged_exit ?_
  exact okFlagged_max (okFlagged_max (okFlagged_max (okFlagged_max (landExit_okFlagged _)
    (hx _ _ _ _)) (okFlagged_ite (Or.inr rfl) (Or.inl rfl)))
    (okFlagged_ite (Or.inr rfl) (Or.inl rfl))) (okFlagged_ite (Or.inl rfl) (Or.inr rfl))



/-- **A for `land`'s planner, with the report's success as a hypothesis.** Both real
branches are covered: when `landStore`'s guard fires the whole thing is the reply alone
(`landStore_refusal_replyOnly`), and when it does not, the reply can only say success or
flagged, so A's `refusalCode` hypothesis cannot hold.

`hrep` is the one thing not discharged here, and it is NOT an assumption about the
planner: `Impl/Fast/LandMainLast.lean` proves the store fact behind it -- after a batch
whose last record lands `cid`, the reloaded store has `cid` as `main`'s last, which is
`reportDataOn`'s first check. What is missing between the two is only the bridge from
`landStore`'s ACTIONS to the FRAMES `load_append` speaks about. -/
theorem land_refusal_no_effect_of_report (inp : Input) (json : Bool) (ws : String)
    (o l : Bytes) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId)
    (cid : ChangeId)
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat}
    (pr : List (List String × Bytes) × List (List String × String))
    (hx : ExtraOkFlagged extra)
    (hrep : ∀ e, reportData ((⟨o, l⟩ : Disk).performAll
        (landStore o l pr.1 dir ag it rd on cid)).objs
      ((⟨o, l⟩ : Disk).performAll (landStore o l pr.1 dir ag it rd on cid)).log cid
        ≠ .error e)
    (n : Nat)
    (hn : exitOf (landWithP inp json ws o l dir ag it rd on cid extra pr) = some n)
    (hr : refusalCode n = true) :
    NoEffect (landWithP inp json ws o l dir ag it rd on cid extra pr) := by
  unfold landWithP at hn ⊢
  dsimp only at hn ⊢
  by_cases hg : snapAppends ((landStore o l pr.1 dir ag it rd on cid).take 3) = true
  · exfalso
    rw [hg] at hn
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hn
    unfold landReply at hn
    cases hrd : reportData ((⟨o, l⟩ : Disk).performAll
        (landStore o l pr.1 dir ag it rd on cid)).objs
      ((⟨o, l⟩ : Disk).performAll (landStore o l pr.1 dir ag it rd on cid)).log cid with
    | error e => exact hrep e hrd
    | ok x =>
      obtain ⟨st2, c, r⟩ := x
      rw [hrd] at hn
      obtain ⟨k, hk, hof⟩ :=
        landReplyOf_ok_exitOkFlagged inp json ws dir cid pr.2 false st2 c r hx
      rw [exitOf_append, hk] at hn
      cases hn
      rw [not_refusalCode_of_okFlagged hof] at hr
      exact absurd hr (by decide)
  · have hf : snapAppends ((landStore o l pr.1 dir ag it rd on cid).take 3) = false := by
      simpa using hg
    rw [hf]
    simp only [Bool.not_false, ↓reduceIte]
    refine noEffect_of_replyOnly ?_
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨noOut_replyOnly json (landStore_refusal_replyOnly o l pr.1 dir ag it rd on cid hf),
      failA_replyOnly _ _⟩


#print axioms load_of_snapAppends
#print axioms landExit_okFlagged
#print axioms landReplyOf_ok_exitOkFlagged
#print axioms land_refusal_no_effect_of_report
end Mochi.Impl.Agent
