import Mochi.Remote.ReqB

/-! Status reads only the workspace files and base. In particular it never
reads the import graph, gate facts, read capture or clock. -/
namespace Mochi.Remote.StatusInput
open Mochi.Impl Mochi.Impl.Agent Mochi.Impl.Fast

def make (files : List (List String × ByteArray)) (base : ByteArray) : InputB := { files, base }

theorem status_eq (j : Bool) (ws : String) (inp : InputB) (st : FState) :
    statusActs j ws (make inp.files inp.base).toInput st = statusActs j ws inp.toInput st := rfl

#print axioms status_eq
end Mochi.Remote.StatusInput
