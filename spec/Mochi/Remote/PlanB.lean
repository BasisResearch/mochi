import Mochi.Hot.ThunkedI
import Mochi.Remote.DaemonB
import Mochi.Remote.WsNewB
import Mochi.Remote.HeadCkW
import Mochi.Remote.HeadCkS
import Mochi.Remote.Raws
import Mochi.Remote.Bundle
import Mochi.Remote.Histories
import Mochi.Remote.SearchG
import Mochi.Remote.Bix
import Mochi.Remote.FlatReads

/-!
# C27 E2: the daemon's plan on an array snapshot

The daemon's snapshot holds the store files as lists of bytes (`Snap`), on
Cove about 21 GB resident for 290 MB of objects. `SnapB` holds them as byte
arrays. `planOnBH` plans on a `SnapB` what `planOnGH` plans on the `Snap` it
stands for (`planOnBH_eq`), and `planOnBI` what `planOnGI` does
(`planOnBI_eq`): the bytes become a list only where a plan reads them (a
`pull`, and the branches the `K` copies force). The array daemon
(`DaemonB`) keeps the daemon's statements (`daemonB_run`, `daemonB_acked`,
`daemonB_snaps`), and plans only on its snapshot (`dNextB_congr`), so a landing
planned with the kept flags table steps as `planOnBH` does (`planOnBI_itemsC`).
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def agentOnBH (prov : Bool) (cmd : ACmd) (inp : Input) (S : SnapB) : List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnGHK (prov && hotGate st) cmd inp ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st

def planOnBH (prov : Bool) (now : Nat) : Req → SnapB → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOnBH prov cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | .pull n h log, S => ⟨none, [], pullReply n h log S.o.toList S.l.toList⟩
  | .forge q, S => ⟨none, [], .acts (forgeOn q ⟨[], [], S.st⟩)⟩
  | .search a, S => ⟨none, [], .acts (searchOn a ⟨[], [], S.st⟩)⟩

theorem agentOnBH_eq (prov : Bool) (cmd : ACmd) (inp : Input) (S : SnapB) :
    agentOnBH prov cmd inp S = agentOnGH prov cmd inp S.toSnap := by
  obtain ⟨o, l, s⟩ := S
  cases s with
  | error e => rfl
  | ok st => exact runAOnGHK_eq (prov && hotGate st) cmd inp o.toList l.toList st

/-- **The array plan is the plan from the head source** on the snapshot it stands for. -/
theorem planOnBH_eq (prov : Bool) (now : Nat) (req : Req) (S : SnapB) :
    planOnBH prov now req S = planOnGH prov now req S.toSnap := by
  cases req with
  | agent cmd inp => simp only [planOnBH, planOnGH, agentOnBH_eq]
  | _ => rfl

def agentOnBI (prov : Bool) (its : FState → Except String (List Item)) (cmd : ACmd) (inp : Input) (S : SnapB) :
    List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnGIK (prov && hotGate st) its cmd inp ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st

def planOnBI (prov : Bool) (its : FState → Except String (List Item)) (now : Nat) : Req → SnapB → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOnBI prov its cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | r, S => planOnBH prov now r S

theorem agentOnBI_eq (prov : Bool) (its : FState → Except String (List Item)) (cmd : ACmd) (inp : Input)
    (S : SnapB) : agentOnBI prov its cmd inp S = agentOnGI prov its cmd inp S.toSnap := by
  obtain ⟨o, l, s⟩ := S
  cases s with
  | error e => rfl
  | ok st => exact runAOnGIK_eq (prov && hotGate st) (its := its) cmd inp o.toList l.toList st

/-- **The array plan with a conflicts list is `planOnGI`'s** on the snapshot it stands for. -/
theorem planOnBI_eq (prov : Bool) (its : FState → Except String (List Item)) (now : Nat) (req : Req)
    (S : SnapB) : planOnBI prov its now req S = planOnGI prov its now req S.toSnap := by
  cases req with
  | agent cmd inp => simp only [planOnBI, planOnGI, agentOnBI_eq]
  | pull n h log => exact planOnBH_eq prov now (.pull n h log) S
  | forge q => exact planOnBH_eq prov now (.forge q) S
  | search a => exact planOnBH_eq prov now (.search a) S

/-- **The array daemon plans only on its snapshot** (`dNext_congr`, for `dNextB`). -/
theorem dNextB_congr {mk mk' : Nat → Req → SnapB → Plan} {s : DStateB}
    (h : ∀ c S0 pend begun, s = .wal c (some S0) pend begun → ∀ now req, mk now req S0 = mk' now req S0) :
    dNextB mk s = dNextB mk' s := by
  cases s with
  | wal c S pend begun =>
    cases hw : Crash.walNext c with
    | recv k =>
      cases S with
      | none => simp only [dNextB, hw]
      | some S0 =>
        have e := h c S0 pend begun rfl
        cases pend with
        | none => simp only [dNextB, hw, e]
        | some p => simp only [dNextB, hw]; cases begun <;> rfl
    | emit o k => simp only [dNextB, hw]; cases o <;> rfl
    | _ => simp only [dNextB, hw]
  | _ => rfl

/-- **With the snapshot's table, the array plan is `planOnBH`'s.** -/
theorem planOnBI_itemsC (prov : Bool) (rows : List (ChangeId × List Flag)) {S : SnapB}
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → TabOK st rows) (now : Nat) (req : Req) :
    planOnBI prov (itemsC rows) now req S = planOnBH prov now req S := by
  rw [planOnBI_eq, planOnBH_eq]
  exact planOnGI_itemsC prov rows (S := S.toSnap) hT now req

/-! ## The array daemon keeps the daemon's statements -/

/-- A run of the array daemon, its snapshots read through `toSnap`, is a run of
the daemon with the gated plan. -/
theorem daemonB_drun {prov : Bool} {fs evs} (h : DRunB (planOnBH prov) dInitB fs evs) :
    DRun (planOnGH prov) dInit fs (evs.map toEv) :=
  drunB_drun (planOnBH_eq prov) h

theorem dObs_map_toEv : ∀ evs : List DEvB, dObs (evs.map toEv) = dObsB evs
  | [] => rfl
  | e :: es => by
    cases e <;> simp only [List.map_cons, dObs, dObsB, toEv, List.filterMap_cons] <;>
      first | exact dObs_map_toEv es | exact congrArg _ (dObs_map_toEv es)

/-- **The array daemon's filesystem calls are a run of the write-ahead log.** -/
theorem daemonB_run {prov : Bool} {fs evs} (h : DRunB (planOnBH prov) dInitB fs evs) :
    ∃ c fs', Crash.Run .bootO fs (dObsB evs) c fs' := by
  rw [← dObs_map_toEv]; exact daemon_run (daemonB_drun h)

/-- **Replies come after acknowledgements**, in the array daemon. -/
theorem daemonB_acked {prov : Bool} {fs evs} (h : DRunB (planOnBH prov) dInitB fs evs) :
    ∀ pre p S post b, evs = pre ++ .deliver p S :: post → p.batch = some b →
      ∃ pre', pre = pre' ++ [.obs (.begin b), .obs .ack] := by
  intro pre p S post b he hb
  obtain ⟨pre', hp⟩ := daemon_acked (daemonB_drun h) (pre.map toEv) p S.toSnap (post.map toEv) b
    (by rw [he]; simp [toEv]) hb
  have hl := congrArg List.length hp
  simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at hl
  obtain ⟨q, r, hq, hr, rfl⟩ : ∃ q r, q.length = pre'.length ∧ r.length = 2 ∧ pre = q ++ r :=
    ⟨pre.take pre'.length, pre.drop pre'.length, by simp; omega, by simp; omega, by simp⟩
  refine ⟨q, ?_⟩
  rw [List.map_append] at hp
  have h2 := List.append_inj_right hp (by simpa using hq)
  match r, hr with
  | [x, y], _ =>
    cases x <;> cases y <;> simp_all [toEv]

/-- **The array daemon's snapshots** are those of the daemon: published ones are
boot snapshots, each delivered one is the last one after the plan made on it,
and every one is the load of its bytes. -/
theorem daemonB_snaps {prov : Bool} {fs evs} (h : DRunB (planOnBH prov) dInitB fs evs) :
    (∀ pre S post, evs = pre ++ .publish S :: post → ∃ co cl, S.toSnap = Snap.boot co cl) ∧
    (∀ pre p S post, evs = pre ++ .deliver p S :: post →
      ∃ S0, lastSnap (pre.map toEv) = some S0 ∧ S.toSnap = S0.after p ∧
        (∃ now req, p = planOnGH prov now req S0)) ∧
    (∀ pre S post, (evs = pre ++ .publish S :: post ∨ ∃ p, evs = pre ++ .deliver p S :: post) →
      SnapOK S.toSnap) := by
  obtain ⟨h1, h2, h3⟩ := daemon_snaps (planOnGH_ok prov) (daemonB_drun h)
  refine ⟨fun pre S post he => h1 (pre.map toEv) S.toSnap (post.map toEv) (by rw [he]; simp [toEv]),
    fun pre p S post he => h2 (pre.map toEv) p S.toSnap (post.map toEv) (by rw [he]; simp [toEv]),
    fun pre S post he => h3 (pre.map toEv) S.toSnap (post.map toEv) ?_⟩
  rcases he with he | ⟨p, he⟩
  · exact .inl (by rw [he]; simp [toEv])
  · exact .inr ⟨p, by rw [he]; simp [toEv]⟩

/-! ## Reads on an array snapshot -/

/-- The snapshot with no bytes: for the functions that read only the state
(`forgeOn`, `searchOn`, `gateOn`, `Flat.readFl` and `Rix.readIx` on their
requests, the head checkpoint), it gives what `S.toSnap` gives. -/
def SnapB.hollow (S : SnapB) : Snap := ⟨[], [], S.st⟩

/-- A read's plan on an array snapshot (`readB_eq`). -/
def readB (now : Nat) (req : Req) (S : SnapB) : Plan :=
  match req with
  | .pull n h log => ⟨none, [], pullReply n h log S.o.toList S.l.toList⟩
  | .agent .. => planOnBH false now req S
  | _ => planOn now req S.hollow

theorem readB_eq (now : Nat) (req : Req) (S : SnapB) :
    readB now req S = planOnGH false now req S.toSnap := by
  cases req with
  | agent cmd inp => exact planOnBH_eq false now (.agent cmd inp) S
  | _ => rfl

/-- `workspace new` on a single head, answered as bytes on an array snapshot:
`WsNewB.planOnB`'s answer when it has no batch and reads no bytes. -/
def wsNewOnB (now : Nat) (rt : Http.Route) (req : Req) (S : SnapB) : Option (List Action × ByteArray) :=
  match rt, req, S.st with
  | .proto b _, .agent (.wsNew n none json) inp, .ok st =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match st.frontier with
      | [f] => some ([event now "workspace_new" [("workspace", .str n), ("base", (Base.change f).toJ)]],
          WsNewB.wsNewBytes b now json n st f)
      | _ => none
    else none
  | .proto b _, .agent (.wsView n json) inp, .ok st =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match st.frontier with
      | [f] => some ([event now "workspace_new" [("workspace", .str n), ("base", (viewMarker [f]).toJ)]],
          WsNewB.wsNewBytesMark b now json n st f (viewMarker [f]))
      | _ => none
    else none
  | _, _, _ => none

/-- **The array `workspace new` answer is the plan's**: no batch, its server
messages, and its reply rendered (`WsNewB.planOnB_eq`). -/
theorem wsNewOnB_eq {now : Nat} {rt : Http.Route} {req : Req} {S : SnapB} {srv : List Action}
    {bytes : ByteArray} (h : wsNewOnB now rt req S = some (srv, bytes)) :
    let p := planOn now req S.toSnap
    p.batch = none ∧ p.server = srv ∧ renderB rt p.reply = bytes := by
  have he := WsNewB.planOnB_eq now rt req S.toSnap
  have hw : WsNewB.planOnB now rt req S.toSnap = (none, srv, bytes) := by
    unfold wsNewOnB at h
    unfold WsNewB.planOnB
    obtain ⟨o, l, st⟩ := S
    simp only [SnapB.toSnap] at h ⊢
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp_all
        · exact absurd h (by simp)
      · exact absurd h (by simp)
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp_all
        · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  rw [hw] at he
  simp only [Prod.mk.injEq] at he
  exact ⟨he.1.symm, he.2.1.symm, he.2.2.symm⟩

end Mochi.Remote

namespace Mochi.Remote

/-- Requests whose plan reads only the snapshot's state: forge queries and searches. -/
def stateOnly : Req → Bool
  | .forge _ | .search _ => true
  | _ => false

/-- **A forge query or a search plans the same on the hollow snapshot**, so the
reads (`Flat.readFl2_eq`, `Rix.readIx_eq`, `readBd_eq`, ..., all of which answer
only such requests) can be given `S.hollow` instead of the lists of `S.toSnap`. -/
theorem planOn_hollow (now : Nat) (req : Req) (S : SnapB) (h : stateOnly req = true) :
    planOn now req S.hollow = planOn now req S.toSnap := by
  cases req <;> simp [stateOnly] at h <;> rfl

theorem ckReplyB_hollow (S : SnapB) (fl : Flat.Flat) :
    HeadCk.ckReplyB S.hollow fl = HeadCk.ckReplyB S.toSnap fl := rfl

theorem ckStreamReplyB_hollow (S : SnapB) (fl : Flat.Flat) :
    HeadCk.ckStreamReplyB S.hollow fl = HeadCk.ckStreamReplyB S.toSnap fl := rfl

/-- Every read the daemon answers from an index is of a forge query. -/
theorem uses_stateOnly (req : Req)
    (h : Flat.usesRw req || Flat.usesBd req || Flat.usesHs req || Flat.usesSr req || Flat.usesBl req ||
      Flat.usesFl2 req || Rix.usesIx req = true) : stateOnly req = true := by
  cases req with
  | forge q => rfl
  | _ => simp [Flat.usesRw, Flat.usesBd, Flat.usesHs, Flat.usesSr, Flat.usesBl, Flat.usesFl2, Flat.usesFl,
      Rix.usesIx] at h

end Mochi.Remote
