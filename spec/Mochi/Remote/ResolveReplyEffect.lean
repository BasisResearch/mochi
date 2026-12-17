import Mochi.Remote.ResolveRefusalPacked

/-! Kiran-approved per-attempt JSON resolve claims. Existing planners and
statements stay unchanged; only stdout JSON changes. -/
namespace Mochi.Remote.ResolveReplyEffect
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json
open ResolveNoLoss (replyActs)

def effects (p : Plan) : List Action :=
  (match p.batch with
   | none => []
   | some b => [.append objFile (frames b.objs), .append logFile (frames b.recs)]) ++
  p.server ++ replyActs p

/-- Inspect tags without framing or expanding file payloads. -/
def claim (p : Plan) : Claim :=
  ⟨p.batch.isSome || !(appendsOf (p.server ++ replyActs p)).isEmpty,
    (writesOf (p.server ++ replyActs p)).map (·.1),
    rmtreesOf (p.server ++ replyActs p)⟩

theorem claim_eq (p : Plan) : claim p = claimOf (effects p) := by
  cases hb : p.batch <;> simp [claim,claimOf,effects,hb,appendsOf,writesOf,rmtreesOf,
    List.filterMap_append]

def landed (b : Bytes) : Option Nat :=
  match (Record.codec Codec.bytes).decode b with
  | some (.land n) => some n
  | _ => none

def change (p : Plan) : Option Nat :=
  p.batch.bind fun b => b.recs.reverse.findSome? landed

theorem landed_enc (n : Nat) :
    landed ((Record.codec Codec.bytes).enc (.land n)) = some n := by
  simp [landed,Codec.decode_encode]

def number : Option Nat → Mochi.Forge.Json.J
  | some n => .num n
  | none => .null

def oldNumber (kv : List (String × Mochi.Forge.Json.J)) (key : String) : Option Nat :=
  match kv.lookup key with | some (.num n) => some n | _ => none

def replay (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) : Option Nat :=
  if p.batch.isNone then (oldNumber kv "replayed_change").orElse (fun _ => oldNumber kv "change")
  else none

def revised (key : String) : Bool :=
  key == "committed" || key == "change" || key == "wrote" ||
  key == "removed" || key == "replayed_change"

def report (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) : List (String × Mochi.Forge.Json.J) :=
  [("committed", .bool (claim p).committed), ("change", number (change p)),
   ("wrote", .arr ((claim p).wrote.map .str)),
   ("removed", .arr ((claim p).removed.map .str)),
   ("replayed_change", number (replay p kv))] ++ kv.filter (fun f => !revised f.1)

/-- The parsed fields describe the effects, not the old report's assertion. -/
theorem report_claim (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) :
    (report p kv).lookup "committed" = some (.bool (claimOf (effects p)).committed) ∧
    (report p kv).lookup "change" = some (number (change p)) ∧
    (report p kv).lookup "wrote" = some (.arr ((claimOf (effects p)).wrote.map .str)) ∧
    (report p kv).lookup "removed" = some (.arr ((claimOf (effects p)).removed.map .str)) ∧
    (report p kv).lookup "replayed_change" = some (number (replay p kv)) := by
  rw [← claim_eq]
  simp [report,List.lookup]

theorem replay_no_commit (p : Plan) (hb : p.batch = none)
    (ha : appendsOf (p.server ++ replyActs p) = []) :
    (claim p).committed = false ∧ change p = none := by
  simp [claim,change,hb,ha]

def readOut (b : Bytes) : Option Mochi.Forge.Json.J :=
  (String.fromUTF8? b.toByteArray).bind fun text => parse text.toList.dropLast

theorem readOut_outJ (j : Mochi.Forge.Json.J) :
    readOut (String.ofList (j.enc ++ ['\n'])).toUTF8.toList = some j := by
  simp only [readOut,BA.toByteArray_toList]
  have hs (s : String) : String.fromUTF8? s.toUTF8 = some s := by
    simp [String.fromUTF8?,String.toUTF8,String.fromUTF8,s.isValidUTF8]
  simp only [hs,Option.bind_some,String.toList_ofList,List.dropLast_concat,parse_enc]

def out (p : Plan) (b : Bytes) : Bytes :=
  match readOut b with
  | some (.obj kv) => (String.ofList ((Mochi.Forge.Json.J.obj (report p kv)).enc ++ ['\n'])).toUTF8.toList
  | _ => b

def action (p : Plan) : Action → Action
  | .out b => .out (out p b)
  | a => a

def acts (p : Plan) (as : List Action) : List Action := as.map (action p)

def annotate (cmd : ACmd) (p : Plan) : Plan :=
  match cmd, p.reply with
  | .resolve _ _ _ _ true, .acts as =>
    if ResolveAtomic.exitCode as == some exitOk then { p with reply := .acts (acts p as) }
    else p
  | _, _ => p

theorem acts_appends (p : Plan) (as : List Action) : appendsOf (acts p as) = appendsOf as := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [acts,action,appendsOf] at ih ⊢ <;> exact ih

theorem acts_writes (p : Plan) (as : List Action) : writesOf (acts p as) = writesOf as := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [acts,action,writesOf] at ih ⊢ <;> exact ih

theorem acts_removed (p : Plan) (as : List Action) : rmtreesOf (acts p as) = rmtreesOf as := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [acts,action,rmtreesOf] at ih ⊢ <;> exact ih

theorem acts_events (p : Plan) (as : List Action) : eventsOf (acts p as) = eventsOf as := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [acts,action,eventsOf] at ih ⊢ <;> exact ih

theorem acts_claim (p : Plan) (as : List Action) : claimOf (acts p as) = claimOf as := by
  simp only [claimOf,acts_appends,acts_writes,acts_removed]

theorem acts_exit (p : Plan) (as : List Action) :
    ResolveAtomic.exitCode (acts p as) = ResolveAtomic.exitCode as := by
  unfold ResolveAtomic.exitCode acts
  rw [← List.map_reverse, List.findSome?_map]
  simp only [Function.comp_def]
  congr 1
  funext a
  cases a <;> rfl

theorem annotate_batch (cmd : ACmd) (p : Plan) : (annotate cmd p).batch = p.batch := by
  cases cmd <;> try rfl
  case resolve ids ws it rd j =>
    cases j <;> try rfl
    cases hr : p.reply <;> simp only [annotate,hr]
    split <;> rfl

theorem annotate_server (cmd : ACmd) (p : Plan) : (annotate cmd p).server = p.server := by
  cases cmd <;> try rfl
  case resolve ids ws it rd j =>
    cases j <;> try rfl
    cases hr : p.reply <;> simp only [annotate,hr]
    split <;> rfl

def forReq (r : Req) (p : Plan) : Plan :=
  match r with | .agent cmd _ => annotate cmd p | _ => p

def forB (r : ReqB) (p : Plan) : Plan :=
  match r with | .agent cmd _ | .other (.agent cmd _) => annotate cmd p | _ => p

def pair (cmd : ACmd) (q : Option Crash.Batch × List Action) : Option Crash.Batch × List Action :=
  let p := annotate cmd ⟨q.1, [], .acts q.2⟩
  (p.batch, replyActs p)

def printed : Action → Option Mochi.Forge.Json.J
  | .out b => readOut b
  | _ => none

theorem action_outJ (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) :
    action p (outJ (.obj kv)) = outJ (.obj (report p kv)) := by
  simp only [action,outJ,out,readOut_outJ]

theorem printed_report (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) :
    printed (action p (outJ (.obj kv))) = some (.obj (report p kv)) := by
  rw [action_outJ]
  exact readOut_outJ _

/-- The serialized stdout object, decoded by the actual JSON parser, has all
five approved fields from the effect. No hypothesis asserts their truth. -/
theorem reply_agrees_on_effect (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) :
    (printed (action p (outJ (.obj kv)))).bind (fun j => match j with
      | .obj fields => fields.lookup "committed" | _ => none) =
        some (.bool (claimOf (effects p)).committed) ∧
    (printed (action p (outJ (.obj kv)))).bind (fun j => match j with
      | .obj fields => fields.lookup "change" | _ => none) = some (number (change p)) ∧
    (printed (action p (outJ (.obj kv)))).bind (fun j => match j with
      | .obj fields => fields.lookup "wrote" | _ => none) =
        some (.arr ((claimOf (effects p)).wrote.map .str)) ∧
    (printed (action p (outJ (.obj kv)))).bind (fun j => match j with
      | .obj fields => fields.lookup "removed" | _ => none) =
        some (.arr ((claimOf (effects p)).removed.map .str)) ∧
    (printed (action p (outJ (.obj kv)))).bind (fun j => match j with
      | .obj fields => fields.lookup "replayed_change" | _ => none) =
        some (number (replay p kv)) := by
  simp only [printed_report,Option.bind_some]
  exact report_claim p kv

/-- Errors and every nonzero exit preserve the entire original Plan. -/
theorem annotate_non_success (cmd : ACmd) (p : Plan) (as : List Action)
    (hp : p.reply = .acts as) (h : ResolveAtomic.exitCode as ≠ some exitOk) :
    annotate cmd p = p := by
  cases cmd <;> try rfl
  case resolve ids ws it rd j =>
    cases j <;> simp [annotate,hp,h]

theorem annotate_human (ids : List String) (ws it : String) (rd : List (List String)) (p : Plan) :
    annotate (.resolve ids ws it rd false) p = p := rfl

theorem annotate_other (cmd : ACmd) (p : Plan)
    (h : ∀ ids ws it rd j, cmd ≠ .resolve ids ws it rd j) : annotate cmd p = p := by
  cases cmd <;> try rfl
  exact False.elim (h _ _ _ _ _ rfl)

def effectOnly (as : List Action) : List Action := as.filter (fun a => !replyOnly a)

theorem acts_effectOnly (p : Plan) (as : List Action) : effectOnly (acts p as) = effectOnly as := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [effectOnly,acts,action,replyOnly] at ih ⊢ <;> exact ih

theorem annotate_effectOnly (cmd : ACmd) (p : Plan) :
    effectOnly (effects (annotate cmd p)) = effectOnly (effects p) := by
  cases cmd <;> try rfl
  case resolve ids ws it rd j =>
    cases j <;> try rfl
    cases hr : p.reply <;> simp only [annotate,hr]
    split
    · simp [effects,replyActs,hr,effectOnly,List.filter_append]
      exact acts_effectOnly p _
    · rfl

theorem annotate_claim (cmd : ACmd) (p : Plan) : claim (annotate cmd p) = claim p := by
  cases cmd <;> try rfl
  case resolve ids ws it rd j =>
    cases j <;> try rfl
    cases hr : p.reply <;> simp only [annotate,hr]
    split
    · have hw (A B : List Action) : writesOf (A ++ B) = writesOf A ++ writesOf B := by
        simp [writesOf,List.filterMap_append]
      have hm (A B : List Action) : rmtreesOf (A ++ B) = rmtreesOf A ++ rmtreesOf B := by
        simp [rmtreesOf,List.filterMap_append]
      simp [claim,replyActs,hr,appendsOf_append,hw,hm,acts_appends,acts_writes,acts_removed]
    · rfl

#print axioms claim_eq
#print axioms landed_enc
#print axioms report_claim
#print axioms readOut_outJ
#print axioms reply_agrees_on_effect
#print axioms annotate_non_success
#print axioms annotate_effectOnly
#print axioms annotate_claim


def Agrees (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) : Prop :=
  kv.lookup "committed" = some (.bool (claimOf (effects p)).committed) ∧
  kv.lookup "change" = some (number (change p)) ∧
  kv.lookup "wrote" = some (.arr ((claimOf (effects p)).wrote.map .str)) ∧
  kv.lookup "removed" = some (.arr ((claimOf (effects p)).removed.map .str))

theorem report_agrees (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) : Agrees p (report p kv) :=
  ⟨(report_claim p kv).1,(report_claim p kv).2.1,
    (report_claim p kv).2.2.1,(report_claim p kv).2.2.2.1⟩

theorem out_agrees (p : Plan) (b : Bytes) (kv : List (String × Mochi.Forge.Json.J))
    (h : readOut (out p b) = some (.obj kv)) : Agrees p kv := by
  cases hb : readOut b with
  | none => simp [out,hb] at h
  | some j =>
    cases j with
    | obj fields =>
      simp only [out,hb,readOut_outJ,Option.some.injEq,Mochi.Forge.Json.J.obj.injEq] at h
      subst kv
      exact report_agrees p fields
    | null => simp [out,hb] at h
    | bool v => simp [out,hb] at h
    | num n => simp [out,hb] at h
    | str v => simp [out,hb] at h
    | arr v => simp [out,hb] at h

theorem acts_agrees (p : Plan) (as : List Action) (b : Bytes)
    (kv : List (String × Mochi.Forge.Json.J))
    (hm : Action.out b ∈ acts p as) (h : readOut b = some (.obj kv)) : Agrees p kv := by
  obtain ⟨a,ha,he⟩ := List.mem_map.1 hm
  cases a with
  | out original =>
    simp only [action,Action.out.injEq] at he
    cases he
    exact out_agrees p original kv h
  | _ => cases he

theorem agrees_congr (p q : Plan) (hb : q.batch = p.batch) (hc : claim q = claim p)
    (kv : List (String × Mochi.Forge.Json.J)) : Agrees q kv ↔ Agrees p kv := by
  simp only [Agrees,← claim_eq,change,hb,hc]

/-- Every parsed JSON object actually emitted by the successful command
matches the final Plan's effects. There is no premise asserting a claim,
forbidding a retry or postulating a coherent loaded state. -/
theorem resolve_reply_agrees (ids : List String) (ws it : String) (rd : List (List String))
    (p : Plan) (as : List Action) (hp : p.reply = .acts as)
    (hx : ResolveAtomic.exitCode as = some exitOk) (b : Bytes)
    (kv : List (String × Mochi.Forge.Json.J))
    (hm : Action.out b ∈ replyActs (annotate (.resolve ids ws it rd true) p))
    (hj : readOut b = some (.obj kv)) :
    Agrees (annotate (.resolve ids ws it rd true) p) kv := by
  apply (agrees_congr p _ (annotate_batch _ _) (annotate_claim _ _) kv).2
  have he : replyActs (annotate (.resolve ids ws it rd true) p) = acts p as := by
    simp [annotate,hp,hx,replyActs]
  rw [he] at hm
  exact acts_agrees p as b kv hm hj

#print axioms resolve_reply_agrees


theorem oldNumber_report_replay (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) :
    oldNumber (report p kv) "replayed_change" = replay p kv := by
  simp only [oldNumber,(report_claim p kv).2.2.2.2]
  cases replay p kv <;> rfl

theorem oldNumber_report_change (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) :
    oldNumber (report p kv) "change" = change p := by
  simp only [oldNumber,(report_claim p kv).2.1]
  cases change p <;> rfl

theorem retained_report (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) :
    (report p kv).filter (fun f => !revised f.1) = kv.filter (fun f => !revised f.1) := by
  simp [report,List.filter_append,List.filter_filter,revised]

theorem replay_report (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) :
    replay p (report p kv) = replay p kv := by
  unfold replay
  by_cases hb : p.batch.isNone = true
  · rw [if_pos hb,oldNumber_report_replay,oldNumber_report_change]
    have hbn := Option.isNone_iff_eq_none.1 hb
    have hc : change p = none := by simp [change,hbn]
    simp [hc,replay,hbn]
  · simp [hb]

theorem report_idempotent (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) :
    report p (report p kv) = report p kv := by
  rw [report,retained_report,replay_report]
  rfl

theorem out_idempotent (p : Plan) (b : Bytes) : out p (out p b) = out p b := by
  cases hb : readOut b with
  | none => simp [out,hb]
  | some j =>
    cases j <;> simp only [out,hb,readOut_outJ,report_idempotent]

theorem acts_idempotent (p : Plan) (as : List Action) : acts p (acts p as) = acts p as := by
  unfold acts
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  cases a <;> simp [Function.comp_def,action,out_idempotent]

theorem out_congr (p q : Plan) (hb : p.batch = q.batch) (hc : claim p = claim q)
    (b : Bytes) : out p b = out q b := by
  simp only [out]
  cases readOut b with
  | none => rfl
  | some j =>
    cases j <;> try rfl
    simp only [report,change,replay,hb,hc]

theorem acts_congr (p q : Plan) (hb : p.batch = q.batch) (hc : claim p = claim q)
    (as : List Action) : acts p as = acts q as := by
  unfold acts
  apply List.map_congr_left
  intro a ha
  cases a <;> try rfl
  simp only [action,out_congr p q hb hc]

#print axioms report_idempotent
#print axioms out_idempotent


theorem annotate_success (ids : List String) (ws it : String) (rd : List (List String))
    (p : Plan) (as : List Action) (hp : p.reply = .acts as)
    (hx : ResolveAtomic.exitCode as = some exitOk) :
    annotate (.resolve ids ws it rd true) p = { p with reply := .acts (acts p as) } := by
  simp [annotate,hp,hx]

theorem annotate_idempotent (cmd : ACmd) (p : Plan) :
    annotate cmd (annotate cmd p) = annotate cmd p := by
  cases cmd <;> try rfl
  case resolve ids ws it rd j =>
    cases j <;> try rfl
    cases hp : p.reply with
    | store o l => simp [annotate,hp]
    | fail e => simp [annotate,hp]
    | acts as =>
      by_cases hx : ResolveAtomic.exitCode as = some exitOk
      · have hq : (annotate (.resolve ids ws it rd true) p).reply = .acts (acts p as) := by
          simp [annotate,hp,hx]
        have he : annotate (.resolve ids ws it rd true) (annotate (.resolve ids ws it rd true) p) =
            { annotate (.resolve ids ws it rd true) p with
              reply := .acts (acts (annotate (.resolve ids ws it rd true) p) (acts p as)) } := by
          exact annotate_success ids ws it rd _ _ hq ((acts_exit p as).trans hx)
        rw [he,acts_congr _ p (annotate_batch _ _) (annotate_claim _ _),acts_idempotent,← hq]
      · have he : annotate (.resolve ids ws it rd true) p = p := by simp [annotate,hp,hx]
        rw [he]
        exact he

/-- A lost-acknowledgement replay keeps the durable historical id separate. -/
theorem replay_historical (p : Plan) (kv : List (String × Mochi.Forge.Json.J)) (n : Nat)
    (hb : p.batch = none) (hc : kv.lookup "change" = some (.num n))
    (hr : kv.lookup "replayed_change" = none) :
    (report p kv).lookup "change" = some .null ∧
    (report p kv).lookup "replayed_change" = some (.num n) := by
  simp [report,change,replay,oldNumber,hb,hc,hr,List.lookup,number]

#print axioms annotate_idempotent
#print axioms replay_historical


theorem annotate_reply_noEffect (cmd : ACmd) (p : Plan) :
    NoEffect (replyActs (annotate cmd p)) ↔ NoEffect (replyActs p) := by
  cases cmd <;> try rfl
  case resolve ids ws it rd j =>
    cases j <;> try rfl
    cases hr : p.reply <;> simp only [annotate,hr]
    split
    · simp [replyActs,hr,NoEffect,acts_appends,acts_writes,acts_removed,acts_events]
    · rfl

/-- The A/B composition retains the unrestricted whole-plan refusal promise. -/
theorem resolve_refusal_no_effect (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (p : Plan) (as : List Action)
    (hp : p.reply = .acts as) (n : Nat)
    (hx : ResolveAtomic.exitCode as = some n) (hr : refusalCode n = true) :
    let q := annotate (.resolve ids ws it rd j) (ResolveRefusalGuard.guard (.resolve ids ws it rd j) p)
    q.batch = none ∧ NoEffect q.server ∧ NoEffect (replyActs q) := by
  have h := ResolveRefusalGuard.guard_refusal_no_effect ids ws it rd j p as hp n hx hr
  exact ⟨(annotate_batch _ _).trans h.1,
    (annotate_server _ _).symm ▸ h.2.1,(annotate_reply_noEffect _ _).2 h.2.2⟩

#print axioms resolve_refusal_no_effect


/-- Retry recognition can only name an earlier member of main. -/
theorem prior_landed (st : Mochi.Impl.Fast.FState) (ag it : String) (base : Base)
    (files : List (List String × Bytes)) (n : Nat)
    (h : priorLanding st ag it base files = some n) : n ∈ st.main.toList := by
  exact List.mem_of_find?_eq_some h

theorem prior_landedU (st : Mochi.Impl.Fast.FState) (ag it : String) (base : Base)
    (files : List (List String × Bytes)) (n : Nat)
    (h : priorLandingU st ag it base files = some n) : n ∈ st.main.toList := by
  exact List.mem_of_find?_eq_some h

#print axioms prior_landed
#print axioms prior_landedU

end Mochi.Remote.ResolveReplyEffect
