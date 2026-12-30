import Std.Data.HashMap

/-!
# Numbers a command reports about itself

`Main.reportTiming` sends one record per command. Command phases and counts are
recorded here as the command runs.
-/

namespace Mochi.Shell.Telemetry

initialize facts : IO.Ref (List (String × Nat)) ← IO.mkRef []

/-- An invocation can make several requests, including concurrent auxiliary reads. -/
initialize trace : IO.Ref (Option String) ← IO.mkRef none
initialize sent : IO.Ref Nat ← IO.mkRef 0

def start : IO Unit := do
  let random ← IO.getRandomBytes 16
  let hex := String.join (random.toList.map fun b =>
    String.mk (Nat.toDigits 16 (256 + b.toNat) |>.drop 1))
  trace.set (some hex)

def requestHeaders : BaseIO (Array String) := do
  let some id ← trace.get | return #[]
  let n ← sent.modifyGet fun n => (n + 1, n + 1)
  return #["-H", s!"Mochi-Trace: {id}.{n}"]

def put (k : String) (n : Nat) : BaseIO Unit :=
  facts.modify fun fs => (k, n) :: fs.filter (·.1 != k)

def add (k : String) (n : Nat) : BaseIO Unit :=
  facts.modify fun fs => (k, (fs.lookup k).getD 0 + n) :: fs.filter (·.1 != k)

/-- Run `act`, adding the time it took to fact `k`. -/
def timed (k : String) (act : IO α) : IO α := do
  let t0 ← IO.monoMsNow
  try act finally
    let ms := (← IO.monoMsNow) - t0
    add k ms

/-- A manifest: each path with the ids of its text (`Mochi.Remote.StatusRefs.Held`). -/
abbrev Manifest := List (List String × Option (List Nat))

/-- The paths main has changed, added or removed since `base` that the landing did not
edit. The landed change's own tree holds the base's version of each, so read alone it
reverts them (C31-R-stale-base-tree). -/
def staleCopies (base head : Manifest) (edited : List String → Bool) : List (List String) :=
  let b := Std.HashMap.ofList base
  let h := Std.HashMap.ofList head
  (base.filterMap fun (p, ids) => if h[p]? != some ids && !edited p then some p else none) ++
    (head.filterMap fun (p, _) => if !b.contains p && !edited p then some p else none)

-- b changed on main, c was added there, d was removed; a is the landing's own edit
#guard staleCopies [(["a"], some [1]), (["b"], some [2]), (["d"], some [4]), (["e"], some [5])]
  [(["a"], some [9]), (["b"], some [7]), (["c"], some [3]), (["e"], some [5])]
  (· == ["a"]) == [["b"], ["d"], ["c"]]
#guard staleCopies [(["a"], some [1])] [(["a"], some [1])] (fun _ => false) == []

end Mochi.Shell.Telemetry
