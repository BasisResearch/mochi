import Mochid

-- Synthetic monotonic clock. No store, worker, socket or sleeps.
private def pending : WriterWatch :=
  (({} : WriterWatch).enqueue (100, 8) "agent:refresh").enqueue (110, 9) "agent:land"

#guard ({} : WriterWatch).sample 3600040 3600000 == none
#guard pending.sample 30099 3600000 == none
#guard pending.sample 30100 3600000 == some
  "writer-stall writer_id=- kind=- phase=queue phase_ms=0 writer_ms=0 queued=2 oldest_ms=30000 oldest_id=8 oldest_kind=agent:refresh plan_budget_ms=3600000"

-- The loaded lane may take a later ticket first. Keep the oldest wait and
-- let it trigger a warning even when the current turn is still young.
private def busyWriter : WriterWatch :=
  (pending.take (110, 9) "agent:land" 30000).stage "plan" 30005

#guard busyWriter.poll 30100 0 3600000 == (90100, some
  "writer-stall writer_id=9 kind=agent:land phase=plan phase_ms=95 writer_ms=100 queued=1 oldest_ms=30000 oldest_id=8 oldest_kind=agent:refresh plan_budget_ms=3600000")
#guard busyWriter.poll 90099 90100 3600000 == (90100, none)
#guard (busyWriter.poll 90100 90100 3600000).2.isSome

private def alone : WriterWatch := busyWriter.take (100, 8) "agent:refresh" 90101
#guard alone.sample 120100 3600000 == none
#guard alone.sample 120101 3600000 == some
  "writer-stall writer_id=8 kind=agent:refresh phase=dispatch phase_ms=30000 writer_ms=30000 queued=0 oldest_ms=0 plan_budget_ms=3600000"
#guard ({ alone with current := none } : WriterWatch).sample 3600040 3600000 == none

#eval show IO Unit from do
  for why in ["time", "memory", "plan"] do
    let job ← newFootJob (.other (.pull 0 [] [])) (.now 200 "" [])
    unless outcomeOf (← job.endedAs.get) == "answered" do throw (IO.userError "fresh job")
    job.noteRefusal why
    job.noteRefusal "time"
    unless outcomeOf (← job.endedAs.get) == "refused:" ++ why do
      throw (IO.userError "refusal reason overwritten")
    unless (← job.refused.get).isNone do throw (IO.userError "journal changed terminal state")

  let retired ← newFootJob (.other (.pull 0 [] [])) (.now 200 "" [])
  retired.refused.set (some "memory")
  retired.noteRefusal "time"
  unless outcomeOf (← retired.endedAs.get) == "refused:memory" do
    throw (IO.userError "lost watchdog claim")

-- An off-lane child needs no current writer or waiter. A longer parent
-- attempt must not suppress it. The id is assigned before queueing.
#eval show IO Unit from do
  let job ← newFootJob (.other (.pull 0 [] [])) (.now 200 "" []) (rid := 42)
  let attempts := ({} : Std.HashMap Nat (Nat × Option Nat × Job × Bool × Nat × Option String))
    |>.insert 3 (100, none, job, true, 3600100, none)
  unless pollPlans attempts 30099 0 == (31099, none) do throw (IO.userError "early sample")
  let mixed := attempts.insert 4 (10, none, job, false, 3600010, none)
    |>.insert 5 (150, none, job, true, 3600150, none)
  let expected := "plan-stall attempt=3 request_id=42 kind=pull in_child=true elapsed_ms=30100 budget_ms=3600000 slow_plans=3 slow_children=2"
  unless pollPlans mixed 30200 0 == (90200, some expected) do throw (IO.userError "missed child")
  unless pollPlans mixed 90199 90200 == (90200, none) do throw (IO.userError "unbounded log")
  unless (pollPlans mixed 90200 90200).2.isSome do throw (IO.userError "no repeat")
  unless (pollPlans {} 90200 90200).2.isNone do throw (IO.userError "retired plans")
