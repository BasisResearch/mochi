import Mochi.Forge.Fast
import Mochi.Forge.LogF
import Mochi.Impl.Agent.Cli

namespace Mochi.Foot.OwnerGrouped
open Mochi.Impl Mochi.Impl.Agent Mochi.Forge Mochi.Forge.Repo

@[noinline] def insGroups (g : EMap) (ks : List Path) : List (Path × Nat) :=
  ks.flatMap fun p => (lopsIn g p).filterMap fun o => if isIns o then some (p,o.id) else none

def ins (c : Change R) : List (Path × Nat) := insGroups (groupEdits c.edits) (keys c)

theorem ins_eq (c : Change R) : ins c = Fast.insKeys c := by
  simp only [ins,insGroups,Fast.insKeys,lopsIn_group]

def add (m : Fast.OwnerIx) (c : Change R) : Fast.OwnerIx :=
  (ins c).foldl (fun m k => if m.contains k then m else m.insert k c) m

theorem add_eq (m c) : add m c = Fast.addOwner m c := by
  rw [add,ins_eq]
  rfl

def landed (src : Repo.Src) : List (Change R) :=
  let main := Std.HashSet.ofList src.main
  src.store.filter fun c => main.contains c.id

theorem landed_eq (src : Repo.Src) : landed src = src.landed := by
  simp only [landed,Src.landed,LogF.contains_ofList_iff]

def build (src : Repo.Src) : Fast.OwnerIx := (landed src).foldl add ∅

theorem build_eq (src : Repo.Src) : build src = Fast.ownerIx src := by
  have he : @add = @Fast.addOwner := by funext m c; exact add_eq m c
  simp only [build,landed_eq,he,Fast.ownerIx]

end Mochi.Foot.OwnerGrouped
