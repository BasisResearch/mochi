import Mochi.Foot.LandTextCache
import Mochi.Foot.ForkRows

/-! Run with lake env lean --run DuoCheck.lean. All stores are in memory. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Foot

namespace DuoCheck

-- Pin the selected computation. Byte parity alone would also pass if every
-- checked fork fell back to a full rebuild. The cases below supply witnesses.
example (cache : KeyCache) (R : Rd) (prev : FlatBootReuse.SavedRows) (tip base : Nat)
    (tail : Std.HashSet Nat) (ht : R.main.back? = some tip)
    (hn : ForkRows.candidate cache R prev.1 = some base)
    (hc : ForkRows.check cache R prev.1 tip base = some tail) :
    ForkRows.advance cache R (some prev) = some (ForkRows.build cache R prev tail tip) := by
  simp only [ForkRows.advance, ht, hn, hc]

def same (a b : Plan) : Bool :=
  (a.batch.map fun x => (x.objs,x.recs)) == (b.batch.map fun x => (x.objs,x.recs)) &&
  (Codec.list C.action).enc a.server == (Codec.list C.action).enc b.server &&
  C.resp.enc a.reply == C.resp.enc b.reply

def files (a b : String) : WorkspaceB :=
  [(["run"],a.toUTF8),(["other"],b.toUTF8)]

def seed (d : Disk) (other : String) : IO Disk := do
  let .ok st := FState.load d.objs d.log | throw (IO.userError "seed load")
  let .ok (_,acts) := st.doSnapshotB (files "initial" other) none "seed" other []
    | throw (IO.userError "snapshot")
  return d.performAll acts

def check (d : Disk) (base : Nat) (label : String) (inp : InputB)
    (count : Nat) (json : Bool) (cold : Bool := false) : IO Disk := do
  let ob := d.objs.toByteArray
  let lb := d.log.toByteArray
  let .ok st := FState.loadB ob lb | throw (IO.userError "load")
  let S : RdMachine.SnapF := ⟨Thunk.pure ob, .empty, lb, .ok (StoreRd.ofState st)⟩
  let T : SnapT := ⟨S.o, S.ot, lb, .ok st⟩
  let R := Rd.ofState st
  let tab := if cold then none else buildFlatPrefix R
  let cache := if cold then (⟨{}⟩ : KeyCache) else makeKeys R.obj R.storeOrder.toList
  let inp := {inp with base := (Base.change base).render.toUTF8}
  let req := ReqB.agent (.land "ws" (some "user") label [] json) inp
  let U := LandTreeMemo.snapshot cache (LandTextCache.snapshot tab S)
  let V := {U with rd := U.rd.map fun D => requestStore (WriteTreeMemo.store inp D)}
  let .ok D := V.rd | throw (IO.userError "reader")
  let sel := LandBase.select tab cache V inp
  unless cachedGate cache D.reads do throw (IO.userError "gate")
  let some acts := Duo.tryLand sel cache D.reads 42 "ws" (some "user") label [] json inp
    | throw (IO.userError s!"{label} declined")
  let p := actionsPlan acts
  unless admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p do
    throw (IO.userError s!"{label} admission")
  let some batch := p.batch | throw (IO.userError s!"{label} missing batch")
  unless batch.objs.length == count && batch.recs.length == 2 * count do
    throw (IO.userError s!"{label} expected {count} objects, got {batch.objs.length}")
  let live := LandTextCache.plan tab cache true none 42 req S
  let ref := RepairGate.guardB req T (mkOfGTU true none none none 42 req T)
  unless same p live && same p ref do throw (IO.userError s!"{label} plan mismatch")
  let .ok next := st.extend batch.objs batch.recs | throw (IO.userError "replay")
  unless priorLandingWBU next (preSt next) "user" label (.change base) inp.files == some st.nextChange do
    throw (IO.userError s!"{label} retry missed content ID")
  if count == 2 then
    if (ReplyTabPlan.tryLand sel cache D.reads 42 "ws" (some "user") label [] json inp).isSome then
      throw (IO.userError s!"{label} previous planner accepted a pair")
    let some mode := next.changes[st.nextChange + 1]? | throw (IO.userError "missing companion")
    let expected := if st.main.back? == some base then [st.nextChange]
                    else [st.main.back?.getD 0, st.nextChange]
    unless mode.deps == expected do throw (IO.userError s!"{label} wrong parents {mode.deps}")
    let some prev := st.main.back? | throw (IO.userError "empty seed")
    let N := Rd.ofState next
    let tip := st.nextChange + 1
    let old := some (prev,FlatBootReuse.canonical R prev)
    let target := some (tip,FlatBootReuse.canonical N tip)
    unless ForkRows.advance cache N old == target do
      throw (IO.userError s!"{label} publication disagrees with cold rows")
    if prev != base then
      let some n := ForkRows.candidate cache N prev | throw (IO.userError "no fork candidate")
      unless n == base && (ForkRows.check cache N prev tip n).isSome do
        throw (IO.userError s!"{label} missed fork")
      if (ForkRows.check cache N prev tip st.nextChange).isSome then
        throw (IO.userError s!"{label} accepted a suffix missing the other branch")
    let some bytes := batch.objs[1]? | throw (IO.userError "missing mode bytes")
    let blocked := {D.reads with hasObj := fun h => h == objHash bytes || D.reads.hasObj h}
    if (Duo.tryLand sel cache blocked 42 "ws" (some "user") label [] json inp).isSome then
      throw (IO.userError s!"{label} accepted an existing companion hash")
  IO.println s!"PASS {label} (objects={count})"
  return d.performAll acts

end DuoCheck

def main : IO Unit := do
  let fresh ← DuoCheck.seed ⟨[],[]⟩ "one"
  let .ok st := FState.load fresh.objs fresh.log | throw (IO.userError "seed")
  let some base := st.main.back? | throw (IO.userError "no base")
  let older ← DuoCheck.seed fresh "two"
  for (label,d) in [("fresh",fresh),("older",older)] do
    let inp : InputB := {files := DuoCheck.files "initial" "one", modes := some [modeHeader,(["run"],.exe)]}
    let both := {inp with files := DuoCheck.files "changed" "one"}
    let _ ← DuoCheck.check d base (label ++ " mode") inp 2 true
    let _ ← DuoCheck.check d base (label ++ " combined") both 2 false
    let _ ← DuoCheck.check d base (label ++ " cold combined") both 2 true true
    let _ ← DuoCheck.check d base (label ++ " content") {both with modes := none} 1 true
    let multiple := {both with modes := some [modeHeader,(["run"],.exe),(["other"],.exe)]}
    let _ ← DuoCheck.check d base (label ++ " two chmods") multiple 2 true
    let legacy := {inp with modes := some [(["run"],.exe)]}
    let _ ← DuoCheck.check d base (label ++ " legacy") legacy 2 false
    let _ ← DuoCheck.check d base (label ++ " link")
      {both with modes := some [modeHeader,(["run"],.link)]} 2 true
  let inp : InputB := {files := DuoCheck.files "initial" "one", modes := some [modeHeader,(["run"],.exe)]}
  let marked ← DuoCheck.check fresh base "set executable" inp 2 true
  let unchanged := {inp with files := DuoCheck.files "new" "one", modes := some [modeHeader]}
  let _ ← DuoCheck.check marked base "preserve concurrent chmod" unchanged 1 true
  let unset := {unchanged with modes := some [modeHeader,([".mochi","modes","run"],.exe)]}
  let _ ← DuoCheck.check marked st.nextChange "undo from content marker" unset 2 true
  let _ ← DuoCheck.check marked (st.nextChange + 1) "undo from companion" unset 2 false
  pure ()

