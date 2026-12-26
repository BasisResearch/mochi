import Mochi.Remote.CliRead
import Mochi.Foot.LogAll

/-! The socket-activated CLI GET adapter. Its plan has no batch or server
effects and is interpreted only after the existing store recovery protocol.
Replies are exactly the loaded daemon's existing builders, including complete
merge-preserving logs. Forge history/blame continue through `Http.route`. -/
namespace Mochi.Remote.CliGet
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

def logTarget (h : Http.Head) : Option (Bool × Nat) :=
  if h.method != "GET" then none else
  match splitPath ((h.target.splitOn "?").headD "") with
  | ["api", "cli", "log-json"] => some (true, 0)
  -- `log-json/N` is `log-json` with the limit `-n N` gave, which the JSON reply
  -- used to discard (`LogAll.logRows`). Additive: `log-json` keeps meaning the
  -- whole log, so a client that does not know the limited route is unaffected.
  | ["api", "cli", "log-json", n] => n.toNat?.map (true, ·)
  | ["api", "cli", "log-all", n] => n.toNat?.map (false, ·)
  | _ => none

def target (h : Http.Head) : Option (Bool × CliRead.Target) :=
  let log := logTarget h
  ((log.map fun p => CliRead.Target.log p.2).or (CliRead.parse h)).map fun t =>
    ((log.map (·.1)).getD false, t)

def reply (st : Except String FState) (t : Bool × CliRead.Target) : ByteArray :=
  match t.2 with
  | .log n => Mochi.Foot.LogAll.reply t.1 n st
  | q => CliRead.reply st q

def plan (t : Bool × CliRead.Target) (co cl : Bytes) : Plan :=
  ⟨none, [], .acts [.out (reply (FState.load co cl) t).toList]⟩

def render : Resp → Bytes
  | .acts [.out b] => b
  | .fail e => Http.response 500 "text/plain" e.toUTF8.toList
  | _ => Http.response 500 "text/plain" "invalid CLI read reply\n".toUTF8.toList

theorem plan_readonly (t : Bool × CliRead.Target) (co cl : Bytes) :
    (plan t co cl).batch = none ∧ (plan t co cl).server = [] := ⟨rfl, rfl⟩

theorem render_plan (t : Bool × CliRead.Target) (co cl : Bytes) :
    render (plan t co cl).reply = (reply (FState.load co cl) t).toList := rfl

/-- Same response as `serveCliRead` on its pinned snapshot, with precisely
the live-path cache agreement that the existing daemon already maintains. -/
theorem reply_cached_eq (st : Except String FState) (json : Bool) (t : CliRead.Target)
    (fs : Option (List (Nat × List String)))
    (h : ∀ s, st = .ok s → fs = Mochi.Forge.Repo.files (Mochi.Forge.LogF.srcH s)) :
    reply st (json, t) = (match t with
      | .log n => Mochi.Foot.LogAll.reply json n st
      | q => CliRead.replyPaths st q fs) := by
  cases t with
  | log n => rfl
  | raw p => exact (CliRead.replyPaths_eq st (.raw p) fs h).symm
  | change n => exact (CliRead.replyPaths_eq st (.change n) fs h).symm

#guard target ⟨"GET", "/api/cli/log-all/2", 0, false, none⟩ == some (false, .log 2)
#guard target ⟨"GET", "/api/cli/log-json", 0, false, none⟩ == some (true, .log 0)
-- the limited JSON route carries its limit, and a non-numeric limit is not a log route
#guard target ⟨"GET", "/api/cli/log-json/1", 0, false, none⟩ == some (true, .log 1)
#guard target ⟨"GET", "/api/cli/log-json/0", 0, false, none⟩ == some (true, .log 0)
#guard target ⟨"GET", "/api/cli/log-json/x", 0, false, none⟩ == none
#guard target ⟨"GET", "/api/cli/log/2", 0, false, none⟩ == some (false, .log 2)
#guard target ⟨"POST", "/api/cli/log-all/2", 0, false, none⟩ == none
#guard target ⟨"GET", "/api/cli/log-all/invalid", 0, false, none⟩ == none

#print axioms plan_readonly
#print axioms render_plan
#print axioms reply_cached_eq
end Mochi.Remote.CliGet
