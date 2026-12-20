import Mochi.Forge.CliText
import Mochi.Forge.Wire
import Mochi.Forge.Api
import Mochi.Impl.BCodec

/-! The CLI's existing text, rendered directly from typed forge answers. -/
namespace Mochi.Forge.CliTyped
open Mochi.Impl Mochi.Forge.Json Mochi.Forge.Repo Mochi.Forge.Wire

def line (c : ChangeInfo) : String :=
  let i := c.intent.replace "\n" " "
  s!"{CliText.lpad 5 (toString c.id)} {CliText.pad 14 (CliText.who c.agent)} {if i.length > 160 then (i.take 157).toString ++ "..." else i}"

theorem line_eq (c : ChangeInfo) : line c = CliText.changeLine (changeJ c) := by
  simp [line, CliText.changeLine, CliText.str, CliText.field, changeJ]

def logText (n : Nat) (cs : List ChangeInfo) : String :=
  String.join (((cs.filter (·.landed)).reverse.take n).map fun c => line c ++ "\n")

theorem logText_eq (n : Nat) (cs : List ChangeInfo) :
    logText n cs = String.join ((CliText.logLines (toJ (.changes cs))).take n) := by
  have ha : CliText.arr (toJ (.changes cs)) "changes" = cs.map changeJ := rfl
  have hp (c : ChangeInfo) : (match CliText.field (changeJ c) "landed" with
      | some (.bool false) => false | _ => true) = c.landed := by
    cases h : c.landed <;> simp [CliText.field, changeJ, h]
  have hf : cs.filter (fun c => match CliText.field (changeJ c) "landed" with
      | some (.bool false) => false | _ => true) = cs.filter (·.landed) := by
    apply List.filter_congr
    intro c _
    exact hp c
  simp only [logText, CliText.logLines, ha, List.filter_map, Function.comp_def, hp,
    List.map_reverse, List.map_map, List.map_take, line_eq, hf]
  exact congrArg (fun xs : List ChangeInfo => String.join
    ((xs.map fun c => CliText.changeLine (changeJ c) ++ "\n").reverse.take n)) hf.symm

def editText (e : EditOut) : String :=
  let label := match e.path with
    | some p => "/".intercalate p
    | none => if e.tree then "(tree)" else "(" ++ "/".intercalate e.key ++ ")"
  s!"--- {label}\n" ++ String.join (e.ops.map fun o => o.text ++ "\n") ++
    String.join (e.del.map fun l => "-" ++ l.text ++ "\n") ++
    String.join (e.ins.map fun l => "+" ++ l.text ++ "\n")

def changeText (info : Option ChangeInfo) (edits : List EditOut) : String :=
  match info with
  | none => ""
  | some c => line c ++ "\n" ++ String.join (edits.map editText)

theorem strs_eq (p : List String) : CliText.strs (strsJ p) = p := by
  simp [CliText.strs, strsJ, List.map_map, Function.comp_def]

theorem changeText_eq (i : Nat) (info : Option ChangeInfo) (edits : List EditOut) :
    changeText info edits = CliText.changeText (toJ (.change i info edits)) := by
  cases info with
  | none => rfl
  | some c =>
    simp [changeText, CliText.changeText, toJ, optJ, CliText.field,
      CliText.arr, List.map_map, Function.comp_def]
    rw [line_eq]
    congr 2
    apply List.map_congr_left
    intro e _
    cases hp : e.path <;> cases ht : e.tree <;>
      simp [editText, editJ, hp, ht, CliText.field, CliText.str, CliText.arr,
        optJ, strsJ, CliText.strs, lineJ, opJ, List.map_map, Function.comp_def]

theorem rawBytes_eq (p : String) (b : ByteArray) :
    CliText.rawBytes (toJ (.raw p (some (Api.bytesOut b.toList)))) = some b := by
  simp [CliText.rawBytes, toJ, CliText.field, optJ, natsJ, Api.bytesOut, List.map_map,
    Function.comp_def, BA.toList_eq]

#print axioms line_eq
#print axioms logText_eq
#print axioms changeText_eq
#print axioms rawBytes_eq
end Mochi.Forge.CliTyped
