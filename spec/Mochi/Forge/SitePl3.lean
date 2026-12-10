import Mochi.Forge.SitePl2

/-!
# C16-R-scale: the site answer written into a string

`serveSitePB` and `serveSiteIncFB` print `String.ofList (j.enc ++ ['\n'])`: the answer as a list of
characters, about 24 bytes a character before it becomes a string (kitty, 4,000 landings: a
553 MB answer, a 21.5 GB peak). `serveSitePS` and `serveSiteIncFS` write it into a string with
`Json.encS` (`encS_eq`), and are the same answers (`serveSitePS_eq`, `serveSiteIncFS_eq`).
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo

/-- A value's encoding and a newline, written into a string. -/
def lineS (j : J) : String := (encS j "").push '\n'

theorem lineS_eq (j : J) : lineS j = String.ofList (j.enc ++ ['\n']) := by
  rw [lineS, encS_eq, push_eq, String.empty_append, String.ofList_append]

def serveSiteIncFS (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => [.act (say (lineS (siteIncJFB st (flagsK noFlags log st kept) prev)))]

theorem serveSiteIncFS_eq : @serveSiteIncFS = @serveSiteIncFB := by
  funext noFlags kept prev ck log objs
  unfold serveSiteIncFS serveSiteIncFB
  simp only [lineS_eq]
  rfl

/-- `mochi forge site [--no-flags]`: `serveSitePB`, written into a string. -/
def serveSitePS (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => [.act (say (lineS (siteJPB st (flagsK noFlags log st kept))))]

theorem serveSitePS_eq : @serveSitePS = @serveSitePB := by
  funext noFlags kept ck log objs
  unfold serveSitePS serveSitePB
  simp only [lineS_eq]
  rfl

end Mochi.Forge.Site
