import Mochi.Forge.RestDisk
import Mochi.Forge.SiteFl

/-!
# C16-R-disk S4: the landings from the store's reads

The site's `landings` field: for each landing in the flags table, its flags, its reads and the
landings on main before it, outside its past, that wrote what it read. Here a landing's
change is one read of the index, its past is the ancestor bits, and the writers of each read
come from the writers table, so no landing scans the store.
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Forge.Repo Mochi.Forge.Json Mochi.Forge.Site

/-- A key as the site shows it, with the head tree `T`. -/
def showKeyD (T : List Tree.Op) (pm : Option (Std.HashMap Nat (List String))) (p : Path) : String :=
  showKeyIn ⟨[], [], fun _ => none, T, fun _ => none⟩ pm p

/-- The landings on main before `i`, outside its past, that wrote something in `reads`, in
store order, each with what it wrote of `reads`. -/
def staleD (H : HeadV) (i : ChangeId) (reads : List Path) : List (ChangeId × List Path) :=
  let before := Std.HashSet.ofList (H.main.takeWhile (· != i))
  let cand : Std.HashSet ChangeId := reads.foldl (fun s p => s.insertMany (H.ws p)) {}
  H.ord.filterMap fun j =>
    if before.contains j && cand.contains j && j != i && !(H.pb i j) then
      let ps := reads.filter fun p => (H.ws p).contains j
      if ps ≠ [] then some (j, ps) else none
    else none

/-- The site's `landings` field from the reads, the head tree `T` and its paths `pm`. -/
def tlD (H : HeadV) (T : List Tree.Op) (pm : Option (Std.HashMap Nat (List String)))
    (fl : Option (List (ChangeId × List Flag))) : J :=
  match fl with
  | none => .null
  | some ls => .arr (ls.map fun (i, fs) =>
    let c? := (H.get i).map Forge.Thin.expandT
    J.obj [("change", .num i), ("flags", .arr (fs.map flagJ)),
      ("reads", .arr ((c?.map (·.reads)).getD [] |>.map fun p => .str (showKeyD T pm p))),
      ("stale", match c? with
        | some c => .arr ((staleD H i c.reads).map fun (j, ps) =>
            J.obj [("change", .num j), ("paths", .arr (ps.map fun p => .str (showKeyD T pm p)))])
        | none => .arr [])])

/-- `tabFor` with `main` given. -/
def tabForM (log : Bytes) (M : List ChangeId) (kept : Option String) : Option (List (ChangeId × List Flag)) :=
  match kept.bind parseKeptS with
  | some (ll, lh, m, rows) =>
    if ll ≤ log.length && hash (log.take ll) == lh && m == M.length && nodupGo {} M then some rows else none
  | none => none

end Mochi.Forge.HeadRun
