import Mochi.Impl.Agent.ExitsKnown

/-! # Land's A: the store half

C27-R-spec-family. `land` is excluded from `refusal_has_no_effect` under
`ACmd.refusalUnproved`, and the note there records why: the planner side is settled, and
what is left is ONE store-level obligation. On the path where the batch succeeded,
`landWithP` hands `reportData d2.objs d2.log cid` to the reply, and `reportDataOn`'s first
check is `M.getLast? ≠ some cid` -- "change N is not the last landing". If that could fire
on a landing that just succeeded, the reply would be `noOut sa ++ failA`: appends present,
exit `exitFailed`, a refusal that committed.

It cannot, and these are the steps of why. `load_append` already says the reloaded store is
the same `st.extend` that `landChecked` itself computes, so the question reduces to what
the replay does with the batch's records -- whose last is a `.land cid`.

`FState.land` pushes onto `main`, so a landed change is `main`'s last (`land_main_push`,
`land_main_last`), and replaying a `.land` record does exactly that and appends to the log
(`replay_land_main`). And the fold over the record list carries that to the end
(`replay_last_land`): a replay whose LAST record lands `c` leaves `c` as `main`'s last. So
the store half of land's A is closed. -/
namespace Mochi.Impl.Fast
open Mochi Mochi.Impl Mochi.Impl.Cli

/-- `FState.land` pushes the change it lands onto `main`. Definitional, but the `do`-block
guards have to be reduced first: `simp` normalises `if !(deps ⊆ main) then none else some s`
into "the deps ARE all in main, and `s` is the result", so both guard cases land on the same
conjunction rather than on a contradiction. -/
theorem land_main_push {i : ChangeId} {st st' : FState} (h : FState.land i st = some st') :
    st'.main = st.main.push i := by
  cases hc : st.changes[i]? with
  | none => simp [FState.land, hc, Bind.bind, Option.bind] at h
  | some o =>
    by_cases h1 : st.mainSet.contains i = true
    · simp [FState.land, hc, h1, Bind.bind, Option.bind] at h
    · simp [FState.land, hc, h1, Bind.bind, Option.bind] at h
      obtain ⟨-, h⟩ := h
      rw [← h]

/-- **A landed change is `main`'s last** -- exactly what `reportDataOn`'s first check asks
(`M.getLast? ≠ some cid` is its "change N is not the last landing" error). -/
theorem land_main_last {i : ChangeId} {st st' : FState} (h : FState.land i st = some st') :
    st'.main.toList.getLast? = some i := by
  rw [land_main_push h]
  simp [Array.toList_push]



/-- Replaying a `.land` record pushes that change onto `main`: the record's own step is
`FState.land`, and the only other thing it does is append to the log. -/
theorem replay_land_main {c : ChangeId} {st st' : FState}
    (h : FState.replay st (.land c) = .ok st') : st'.main = st.main.push c := by
  cases hl : FState.land c st with
  | none => simp [FState.replay, hl] at h
  | some s =>
    simp [FState.replay, hl, Bind.bind, Option.bind, pure, Except.pure] at h
    rw [← h]
    show s.main = st.main.push c
    exact land_main_push hl



/-- **A replay whose last record lands `c` ends with `c` as `main`'s last.** With
`load_append`, this is the last step of land's A: after the batch is performed the
reloaded store really does have the new change as its newest landing, so `reportDataOn`'s
"change N is not the last landing" cannot fire on a landing that just succeeded.

`Except`'s bind has no simp lemmas in core because `Except.ok t >>= f` is `f t` by
definition -- so the bind is discharged by a type ascription, not by `simp`. -/
theorem replay_last_land {rs : List (Record Cli.Hash)} {c : ChangeId} {s s' : FState}
    (h : (rs ++ [Record.land c]).foldlM FState.replay s = .ok s') :
    s'.main.toList.getLast? = some c := by
  rw [List.foldlM_append] at h
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at h
  cases ht : rs.foldlM FState.replay s with
  | error e =>
    rw [ht] at h
    have h' : (Except.error e : Except String FState) = .ok s' := h
    nomatch h'
  | ok t =>
    rw [ht] at h
    have h' : FState.replay t (Record.land c) = .ok s' := h
    rw [replay_land_main h']
    simp [Array.toList_push]

#print axioms land_main_push
#print axioms land_main_last
#print axioms replay_land_main
#print axioms replay_last_land
end Mochi.Impl.Fast
