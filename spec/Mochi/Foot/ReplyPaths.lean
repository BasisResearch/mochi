import Mochi.Foot.ReplyScan

/-! Reuse the existing `showKeyQ` lookup for every path in one mapped reply.
The scalar path lookup and tree semantics are unchanged. -/
namespace Mochi.Foot.ReplyRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Forge Mochi.Forge.Json

/-- Keep the cache as data until a path is actually rendered. Empty reports
therefore do not acquire a new tree-flattening cost. -/
@[noinline] def showKeyCached (src : Repo.Src)
    (files : Thunk (Option (List (Nat × List String)))) (p : Path) : String :=
  showKeyQ src files.get p

theorem showKeyCached_eq (src : Repo.Src) :
    showKeyCached src (Thunk.mk fun _ => Repo.files src) = showKey src := by
  unfold showKeyCached
  exact showKeyQ_eq src

def staleJPaths (src : Repo.Src) (R2 : Rd) (wit : List (ChangeId × List Path)) : J :=
  let fo : Thunk (Option (List (Nat × List String))) := Thunk.mk fun _ => Repo.files src
  .arr (wit.map fun (i, ps) => .obj [("change", .num i), ("workspace", .str (agent R2 i)),
    ("paths", .arr (ps.map fun p => .str (showKeyCached src fo p)))])

@[csimp] theorem staleJ_eq_paths : @staleJ = @staleJPaths := by
  funext src R2 wit
  simp only [staleJPaths, staleJ, showKeyCached_eq]

def reportJPaths (src : Repo.Src) (R2 : Rd) (c : Change Mochi.Impl.R) (r : Report) : List (String × J) :=
  let fo : Thunk (Option (List (Nat × List String))) := Thunk.mk fun _ => Repo.files src
  [("change", .num c.id), ("flags", .arr (r.flags.map fun f => .str (flagName f))),
   ("stale", staleJPaths src R2 r.staleBy),
   ("conflicts", .arr (r.conflicts.map fun p => .str (showKeyCached src fo p))),
   ("reads", .arr (c.reads.map fun p => .str (showKeyCached src fo p)))]

@[csimp] theorem reportJ_eq_paths : @reportJ = @reportJPaths := by
  funext src R2 c r
  simp only [reportJPaths, reportJ, ← staleJ_eq_paths, showKeyCached_eq]

def reportLinesPaths (src : Repo.Src) (R2 : Rd) (r : Report) : List Action :=
  let fo : Thunk (Option (List (Nat × List String))) := Thunk.mk fun _ => Repo.files src
  [say s!"flags: {showFlags r.flags}\n"] ++
  r.staleBy.map (fun (i, ps) =>
    say s!"stale: {label R2 i} wrote {", ".intercalate (ps.map (showKeyCached src fo))}, which this change read without seeing it\n") ++
  r.conflicts.map fun p => say s!"conflicted: {showKeyCached src fo p}\n"

@[csimp] theorem reportLines_eq_paths : @reportLines = @reportLinesPaths := by
  funext src R2 r
  simp only [reportLinesPaths, reportLines]
  rw [showKeyCached_eq]

def landEventsPaths (now : Nat) (ws : String) (src : Repo.Src) (R2 : Rd)
    (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  let fo : Thunk (Option (List (Nat × List String))) := Thunk.mk fun _ => Repo.files src
  [event now "land" (("workspace", .str ws) :: reportJPaths src R2 c r)] ++
  (r.flags.filter (· != .clean)).map (fun f => event now "flag"
    [("workspace", .str ws), ("change", .num c.id), ("flag", .str (flagName f)),
     ("stale", if f == .stale then staleJPaths src R2 r.staleBy else .arr [])]) ++
  r.conflicts.map fun p => event now "conflict"
    [("workspace", .str ws), ("change", .num c.id), ("path", .str (showKeyCached src fo p))]

@[csimp] theorem landEvents_eq_paths : @landEvents = @landEventsPaths := by
  funext now ws src R2 c r
  simp only [landEventsPaths, landEvents, ← reportJ_eq_paths, ← staleJ_eq_paths, showKeyCached_eq]

end Mochi.Foot.ReplyRd
