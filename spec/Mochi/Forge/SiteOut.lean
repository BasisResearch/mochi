import Mochi.Forge.SitePl3

/-!
# C16-R-scale: the site answer handed over as a string

`serveSitePS` and `serveSiteIncFS` end in `say s`, which is `.out s.toUTF8.toList`: the answer as a
list of bytes, about 24 bytes a byte (kitty, 4,000 landings: a 553 MB answer, most of a 19 GB
peak). `siteText` and `siteIncText` give the same answer as a string, or the same actions when
there is none (`serveSitePS_text`, `serveSiteIncFS_text`), so `mochi forge site` writes the
string's UTF-8 bytes itself, the bytes `say s` stands for.
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo

/-- `mochi forge site`'s answer as a string, or its actions when it has no answer. -/
def siteText (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) :
    Option String × List CAct :=
  match loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ => (some (lineS (siteJPB st (flagsK noFlags log st kept))), [])

theorem serveSitePS_text (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) :
    serveSitePS noFlags kept ck log objs = match siteText noFlags kept ck log objs with
      | (some s, _) => [.act (say s)]
      | (none, acts) => acts := by
  unfold serveSitePS siteText
  cases loadC ck log objs <;> rfl

/-- `mochi forge site-inc`'s answer as a string, or its actions when it has no answer. -/
def siteIncText (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) : Option String × List CAct :=
  match loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ => (some (lineS (siteIncJFB st (flagsK noFlags log st kept) prev)), [])

theorem serveSiteIncFS_text (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) :
    serveSiteIncFS noFlags kept prev ck log objs = match siteIncText noFlags kept prev ck log objs with
      | (some s, _) => [.act (say s)]
      | (none, acts) => acts := by
  unfold serveSiteIncFS siteIncText
  cases loadC ck log objs <;> rfl

end Mochi.Forge.Site
