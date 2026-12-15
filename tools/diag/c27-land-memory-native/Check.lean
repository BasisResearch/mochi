import Mochi.Foot.LandReportThin
import Mochi.Remote.PlanChild

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Foot

namespace Reference
-- The compiler replacement targets tryLand, not acts. Retain its original
-- wrapper under a separate name so both sides cannot become the candidate.
@[noinline] def tryLand (tab : Option TabI) (cache : KeyCache) (R : Rd) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    Option (List Action) :=
  UntouchedRd.acts tab cache R {inp.meta with now} inp.files ws ag it rd json

theorem original_eq : @tryLand = @UntouchedRd.tryLand := rfl
end Reference

def main : IO UInt32 := do
  let seed : WorkspaceB := [(["a.txt"],"a\nb\n".toUTF8),
    (["X.lean"],"def x := 1\ntheorem y : x = 1 := rfl\n".toUTF8),
    (["data.json"],"{\"x\":1}\n".toUTF8)]
  let .ok (st,_) := (default : FState).doSnapshotBA (mkWorkspaceB seed) none "seed" "seed" []
    | throw (IO.userError "seed snapshot failed")
  let works := [seed,seed.map (fun (p,b) => (p,b ++ "changed\n".toUTF8)),
    seed ++ [(["New.lean"],(String.join ((List.range 100).map fun i => s!"def v{i} := {i}\n")).toUTF8)],
    [],[(["bad"],"file".toUTF8),(["bad","child"],"child".toUTF8)]]
  let states := [st,(default : FState),{st with texts := {}},{st with mainSet := {}}]
  let enc := Codec.option (Codec.list C.action)
  let mut cases := 0
  let mut accepted := 0
  let mut declined := 0
  for s in states do
    let R := Rd.ofState s
    for cache in ([⟨{}⟩,makeKeys R.obj R.storeOrder.toList] : List KeyCache) do
      for files in works do
        for base in [Base.change 1,Base.change 999,Base.head s.frontier] do
          for json in [false,true] do
            for reads in ([[],[["a.txt"]]] : List (List (List String))) do
              let inp : InputB := {files,base := base.render.toUTF8,now := 1729}
              let old := Reference.tryLand none cache R 1729 "probe" (some "probe") "memory check" reads json inp
              let new := NativeThin.tryLand none cache R 1729 "probe" (some "probe") "memory check" reads json inp
              unless eqB (enc.enc old).toByteArray (enc.enc new).toByteArray do
                throw (IO.userError s!"native land mismatch {cases}")
              if new.isSome then accepted := accepted + 1 else declined := declined + 1
              cases := cases + 1
  unless accepted > 0 && declined > 0 do throw (IO.userError "missing accepted/declined branch coverage")
  IO.println s!"native land comparisons {cases}; accepted {accepted}; declined {declined}; mismatches 0"
  return 0
