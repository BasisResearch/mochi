import Mochi.Foot.ColdBad
import Mochi.Foot.ReaderIxFuse
import Mochi.Shell.FootRead

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Foot

def main (args : List String) : IO UInt32 := do
  let limit := (args.headD "0").toNat?.getD 0
  let ob ← IO.FS.readBinFile ".mochi/objects"
  let lb ← IO.FS.readBinFile ".mochi/log"
  let t0 ← IO.monoMsNow
  let some D ← Mochi.Shell.FootRead.tables false ob lb | throw (IO.userError "no tables")
  let get := Mochi.Disk.changeAtMS D.objects D.index
  let tabs := fuseTabs get D.small.storeOrder.toList D.small.nextId
  let data := preparedRunDataWith D none tabs.op tabs.anc (depIndex get tabs.op.order) tabs.keyCache tabs.cols
  let R := data.store.reads
  let cache := data.keys
  IO.println s!"reader ms={(← IO.monoMsNow)-t0} main={R.main.size} keys={cache.entries.size}"
  let ps := ColdBad.keys cache R
  let counts := cache.entries.toList.foldl (fun out (_,m) =>
    m.lines.toList.foldl (fun out (p,ids) => out.insert p (out.getD p 0+ids.length)) out)
    ({} : Std.HashMap Path Nat)
  let ps := ps.mergeSort fun a b => counts.getD a 0 ≥ counts.getD b 0
  let ps := if limit == 0 then ps else ps.take limit
  let mut total := 0
  let mut refused := 0
  let mut bad := ({} : Std.HashSet Nat)
  let start ← IO.monoMsNow
  for p in ps do
    let keyStart ← IO.monoMsNow
    match PrefixClean.keyTrace cache R p with
    | none =>
      refused := refused+1
      IO.println s!"refused p={p} ops={counts.getD p 0} ms={(← IO.monoMsNow)-keyStart}"
    | some bits =>
      let marked := ColdBad.marked R p bits
      let ids := (R.main.toList.zip marked.toList).filterMap fun (cid,b) => if b then some cid else none
      bad := ids.foldl (fun out cid => out.insert cid) bad
      let elapsed := (← IO.monoMsNow)-keyStart
      if elapsed ≥ 250 || !ids.isEmpty then
        IO.println s!"key p={p} ops={counts.getD p 0} bad={ids.length} ms={elapsed}"
    total := total+1
  IO.println s!"keys={total} refused={refused} bad={bad.size} ms={(← IO.monoMsNow)-start}"
  return if refused == 0 && bad.size == 0 then 0 else 1
