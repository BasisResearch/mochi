import Mochi.Forge.CliTyped
import Mochi.Forge.LogF
import Mochi.Remote.FlatReads

/-! Loaded CLI reads avoid the all-files line index and unused log metadata. -/
namespace Mochi.Forge.CliLoaded
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Forge.Repo Mochi.Forge.Wire Mochi.Forge.Api Mochi.Forge.LogF

/-- The log renderer reads no dependency edges or written paths. -/
def objectLine (o : CObj) : String :=
  CliTyped.line ⟨o.id, [], [], o.info.agent, o.info.intent, true⟩

def logText (n : Nat) (st : FState) : String :=
  let os := objsOf st
  let merges := Std.HashSet.ofList ((os.filter cIsMerge).map (·.id))
  let landed := Std.HashSet.ofList st.main.toList
  String.join (((os.filter fun o => !merges.contains o.id && landed.contains o.id).reverse.take n).map
    fun o => objectLine o ++ "\n")

theorem logText_eq (n : Nat) (st : FState) :
    logText n st = CliTyped.logText n (changesF st) := by
  simp only [logText, CliTyped.logText, changesF, List.filter_map, Function.comp_def,
    List.filter_filter, List.map_reverse, List.map_take, List.map_map, objectLine, CliTyped.line]
  simp only [Bool.and_comm]

/-- Just the live paths; neither the line graphs of other files nor the log index. -/
def paths (st : FState) : Mochi.Remote.Flat.Flat :=
  ⟨st.storeOrder.size, st.main.size, Repo.files (srcH st), {}, []⟩

theorem change_eq (st : FState) (i : Nat) :
    Mochi.Remote.Flat.changeFl st (paths st) i =
      Mochi.Remote.Flat.changeFl st (Mochi.Remote.Flat.Flat.of st) i := rfl

/-- A raw file, using only its own line graph. -/
def raw (st : FState) (q : String) : Option ByteArray := do
  let f ← resolve (srcH st) q
  let b ← Views.rawOf (srcH st) f
  pure b.toByteArray

theorem raw_eq (st : FState) (q : String) :
    raw st q = CliText.rawBytes (toJ (answer (srcH st) (.raw q))) := by
  change (do let f ← resolve (srcH st) q
             let b ← Views.rawOf (srcH st) f
             pure b.toByteArray) = CliText.rawBytes (toJ (match resolve (srcH st) q with
               | none => .noFile q
               | some f => .raw q ((Views.rawOf (srcH st) f).map bytesOut)))
  cases h : resolve (srcH st) q with
  | none => simp [h, CliText.rawBytes, toJ, CliText.field]
  | some f =>
    cases hb : Views.rawOf (srcH st) f with
    | none => simp [h, hb, CliText.rawBytes, toJ, CliText.field, optJ]
    | some b =>
      simp only [bind, Option.bind, hb, Option.map_some, pure, Pure.pure]
      symm
      simpa only [Mochi.Impl.BA.toList_toByteArray] using CliTyped.rawBytes_eq q b.toByteArray

#print axioms logText_eq
#print axioms change_eq
#print axioms raw_eq
end Mochi.Forge.CliLoaded
