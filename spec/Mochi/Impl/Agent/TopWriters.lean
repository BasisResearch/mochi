import Mochi.Impl.Agent.ReachF
namespace Mochi.Impl.Agent

def sidePast (adj : Std.HashMap Nat (List Nat)) (fuel j : Nat) : Nat × Option (Std.HashSet Nat) :=
  (j, pastF adj fuel j)

def sideHas (es : List (Nat × Nat)) (q : Nat × Option (Std.HashSet Nat)) (i : Nat) : Bool :=
  match q.2 with
  | some s => s.contains i
  | none => reachB es q.1 i

theorem sideHas_eq (adj : Std.HashMap Nat (List Nat)) (fuel j : Nat)
    (es : List (Nat × Nat)) (i : Nat) :
    sideHas es (sidePast adj fuel j) i = reachA adj fuel es j i := by
  unfold sideHas sidePast reachA
  cases pastF adj fuel j <;> rfl

/-- Cache each writer's past as data, once, retaining the original ordered filter. -/
def topWritersF (es : List (Nat × Nat)) (fuel : Nat) (ws : List Nat) : List Nat :=
  let qs := ws.map (sidePast (adjOf es) fuel)
  ws.filter fun i => qs.all fun q => q.1 == i || !sideHas es q i

theorem topWritersF_eq (es : List (Nat × Nat)) (fuel : Nat) (ws : List Nat) :
    topWritersF es fuel ws = ws.filter (fun i => ws.all fun j => j == i || !reachB es j i) := by
  simp only [topWritersF, List.all_map, Function.comp_def, sideHas_eq, reachA_eq]
  rfl
def sideRow (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (fuel : Nat)
    (ws : List Nat) (j : Nat) : Nat × Std.HashSet Nat :=
  let q := sidePast adj fuel j
  (j, Std.HashSet.ofList (ws.filter fun i => sideHas es q i))

theorem sideRow_has (es : List (Nat × Nat)) (fuel : Nat) (ws : List Nat) (j i : Nat)
    (hi : i ∈ ws) : (sideRow es (adjOf es) fuel ws j).2.contains i = reachB es j i := by
  unfold sideRow
  rw [Std.HashSet.contains_ofList]
  apply Bool.eq_iff_iff.2
  simp [hi, sideHas_eq, reachA_eq]

def topWritersBounded (es : List (Nat × Nat)) (fuel : Nat) (ws : List Nat) : List Nat :=
  let qs := ws.map (sideRow es (adjOf es) fuel ws)
  ws.filter fun i => qs.all fun q => q.1 == i || !q.2.contains i

theorem topWritersBounded_eq (es : List (Nat × Nat)) (fuel : Nat) (ws : List Nat) :
    topWritersBounded es fuel ws = topWritersF es fuel ws := by
  rw [topWritersF_eq]
  unfold topWritersBounded
  apply List.filter_congr
  intro i hi
  simp only [List.all_map, Function.comp_def, sideRow_has es fuel ws _ i hi]
  rfl
@[csimp] theorem topWritersF_eq_bounded : @topWritersF = @topWritersBounded := by
  funext es fuel ws
  exact (topWritersBounded_eq es fuel ws).symm

end Mochi.Impl.Agent
