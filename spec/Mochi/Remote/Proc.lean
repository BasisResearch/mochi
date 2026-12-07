import Mochi.Remote.Server

/-!
# A `mochid` request is one process of the store protocol (C18)

`pNext mk` is the whole control of one `mochid` process, as a pure machine:
it follows the store protocol `Crash.walNext` from boot, asks the core for
the request's plan (`mk`, which is `planBytes` of the request) on the bytes
the boot reported, supplies the plan's batch once, and **delivers** the plan
(performs its server messages and sends the reply) when the batch is
acknowledged, or straight after boot if it has none. The shell
(`spec/Mochid.lean`) interprets the machine's actions and decides nothing.

* `proc_run`: every run of the machine is a `Crash.Run` of `walNext` from
  boot, with the same observations, so a server's processes (`mochid`'s and
  `mochi`'s, one at a time under the store lock, with kills and power losses
  between them) form a `Crash.CliTrace`, and `cli_t10`/`cli_t10_stable` hold.
* `deliver_acked`: whenever the machine delivers a plan with batch `b`, the
  two observations just before are `begin b` and `ack`.
* `acked_survives`: in every server trace, a batch that was begun and
  acknowledged is whole (contiguously) in every later recovery.
* `reply_survives`: so a remote landing whose reply was sent survives any
  number of later server crashes.
-/

namespace Mochi.Remote

open Mochi.Crash

inductive PState where
  /-- Following `walNext` at `c`; `pend` is the plan whose batch is pending,
  `begun` whether that batch has begun, `sent` whether the reply went out. -/
  | wal (c : Ctl) (pend : Option Plan) (begun sent : Bool)
  /-- Deliver `p`, then continue at `k`. -/
  | reply (p : Plan) (k : PState)
  | failed (r : Resp)
  | done

inductive PAct where
  | call (x : Call) (k : Ret → PState)
  | emit (o : Obs) (k : PState)
  /-- Give the protocol the batch `b`. -/
  | recv (b : Batch) (k : PState)
  /-- Perform `p.server` and send `p.reply`. -/
  | deliver (p : Plan) (k : PState)
  /-- Send `r` (no reply was sent yet); nothing more. -/
  | fail (r : Resp)
  | done

def stopResp : Resp := .fail "a system call failed on the server; the next request will recover the store\n"

def pNext (mk : Bytes → Bytes → Plan) : PState → PAct
  | .reply p k => .deliver p k
  | .failed r => .fail r
  | .done => .done
  | .wal c pend begun sent =>
    match walNext c with
    | .call x k => .call x fun r => .wal (k r) pend begun sent
    | .emit (.recovered o r) k =>
      match loadedOf c with
      | none => .emit (.recovered o r) (.failed stopResp)
      | some (co, cl) =>
        let p := mk co cl
        match p.batch with
        | none => .emit (.recovered o r) (.reply p .done)
        | some _ => .emit (.recovered o r) (.wal k (some p) false sent)
    | .emit (.begin b) k => .emit (.begin b) (.wal k pend true sent)
    | .emit .ack k =>
      match pend with
      | some p => .emit .ack (.reply p (.wal k none false true))
      | none => .emit .ack (.wal k none false sent)
    | .recv k =>
      match pend, begun with
      | some p, false =>
        match p.batch with
        | some b => .recv b (.wal (k b) pend false sent)
        | none => .done
      | none, _ => .done
      | some _, true => if sent then .done else .fail notDurable
    | .stop => if sent then .done else .fail stopResp

def pInit : PState := .wal .bootO none false false

/-! ## Runs -/

inductive PEv where
  | obs (o : Obs)
  | deliver (p : Plan)
  | fail (r : Resp)

def obsOf (evs : List PEv) : List Obs := evs.filterMap fun e => match e with | .obs o => some o | _ => none

/-- One process, from `s`, until it is done, fails, or is killed (`cut`). -/
inductive PRun (mk : Bytes → Bytes → Plan) : PState → FS → List PEv → Prop
  | call {s fs x k r fs' evs} : pNext mk s = .call x k → Crash.Step fs x r fs' → PRun mk (k r) fs' evs → PRun mk s fs evs
  | emit {s fs o k evs} : pNext mk s = .emit o k → PRun mk k fs evs → PRun mk s fs (.obs o :: evs)
  | recv {s fs b k evs} : pNext mk s = .recv b k → PRun mk k fs evs → PRun mk s fs evs
  | deliver {s fs p k evs} : pNext mk s = .deliver p k → PRun mk k fs evs → PRun mk s fs (.deliver p :: evs)
  | fail {s fs r} : pNext mk s = .fail r → PRun mk s fs [.fail r]
  | done {s fs} : pNext mk s = .done → PRun mk s fs []
  | cut {s fs} : PRun mk s fs []

/-! ## Statements -/

/-- Every delivery of a plan with a batch comes right after that batch's
`begin` and `ack`. -/
def Acked (evs : List PEv) : Prop :=
  ∀ pre p post b, evs = pre ++ .deliver p :: post → p.batch = some b →
    ∃ pre', pre = pre' ++ [.obs (.begin b), .obs .ack]

/-! ## The machine follows `walNext` -/

def ctlOf : PState → Ctl
  | .wal c .. => c
  | .reply _ k => ctlOf k
  | .failed _ | .done => .stop

theorem pNext_call {mk s x k} (h : pNext mk s = .call x k) :
    ∃ k0, walNext (ctlOf s) = .call x k0 ∧ ∀ r, ctlOf (k r) = k0 r := by
  cases s with
  | wal c pend begun sent =>
    cases hw : walNext c with
    | call x' k' =>
      simp only [pNext, hw, PAct.call.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨k', hw, fun _ => rfl⟩
    | emit o k' =>
      simp only [pNext, hw] at h
      split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp_all
    | recv k' =>
      simp only [pNext, hw] at h
      split at h <;> (try split at h) <;> (try split at h) <;> simp_all
    | stop => simp only [pNext, hw] at h; split at h <;> simp_all
  | reply p k => simp [pNext] at h
  | failed r => simp [pNext] at h
  | done => simp [pNext] at h

theorem pNext_emit {mk s o k} (h : pNext mk s = .emit o k) :
    ∃ k0, walNext (ctlOf s) = .emit o k0 ∧ (ctlOf k = k0 ∨ ctlOf k = .stop) := by
  cases s with
  | wal c pend begun sent =>
    cases hw : walNext c with
    | call x' k' => simp [pNext, hw] at h
    | emit o' k' =>
      refine ⟨k', ?_, ?_⟩
      · simp only [ctlOf, hw]
        simp only [pNext, hw] at h
        split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp_all
      · simp only [pNext, hw] at h
        split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp_all <;>
          (try (obtain ⟨-, rfl⟩ := h)) <;> simp_all [ctlOf]
    | recv k' =>
      simp only [pNext, hw] at h
      split at h <;> (try split at h) <;> (try split at h) <;> simp_all
    | stop => simp only [pNext, hw] at h; split at h <;> simp_all
  | reply p k => simp [pNext] at h
  | failed r => simp [pNext] at h
  | done => simp [pNext] at h

theorem pNext_recv {mk s b k} (h : pNext mk s = .recv b k) :
    ∃ k0, walNext (ctlOf s) = .recv k0 ∧ ctlOf k = k0 b := by
  cases s with
  | wal c pend begun sent =>
    cases hw : walNext c with
    | call x' k' => simp [pNext, hw] at h
    | emit o' k' =>
      simp only [pNext, hw] at h
      split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp_all
    | recv k' =>
      refine ⟨k', hw, ?_⟩
      simp only [pNext, hw] at h
      split at h <;> (try split at h) <;> (try split at h) <;> simp_all <;>
        (try (obtain ⟨rfl, rfl⟩ := h)) <;> simp_all [ctlOf]
    | stop => simp only [pNext, hw] at h; split at h <;> simp_all
  | reply p k => simp [pNext] at h
  | failed r => simp [pNext] at h
  | done => simp [pNext] at h

theorem pNext_deliver {mk s p k} (h : pNext mk s = .deliver p k) : ctlOf k = ctlOf s := by
  cases s <;> simp [pNext] at h
  · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp_all
  · obtain ⟨rfl, rfl⟩ := h; rfl

theorem stop_noobs {mk s fs evs} (h : PRun mk s fs evs) (hs : ctlOf s = .stop) : obsOf evs = [] := by
  induction h with
  | call hn _ _ _ =>
    obtain ⟨_, hw, _⟩ := pNext_call hn; rw [hs] at hw; simp [walNext] at hw
  | emit hn _ _ =>
    obtain ⟨_, hw, _⟩ := pNext_emit hn; rw [hs] at hw; simp [walNext] at hw
  | recv hn _ _ =>
    obtain ⟨_, hw, _⟩ := pNext_recv hn; rw [hs] at hw; simp [walNext] at hw
  | deliver hn _ ih => simpa [obsOf] using ih ((pNext_deliver hn).trans hs)
  | fail => simp [obsOf]
  | done => simp [obsOf]
  | cut => simp [obsOf]

/-- **The machine runs the store protocol.** -/
theorem proc_run {mk s fs evs} (h : PRun mk s fs evs) : ∃ c fs', Crash.Run (ctlOf s) fs (obsOf evs) c fs' := by
  induction h with
  | call hn hs _ ih =>
    obtain ⟨k0, hw, hk⟩ := pNext_call hn
    obtain ⟨c, fs', hr⟩ := ih
    rw [hk] at hr
    exact ⟨c, fs', .call hw hs hr⟩
  | @emit s fs o k evs hn hk ih =>
    obtain ⟨k0, hw, hk0⟩ := pNext_emit hn
    rcases hk0 with e | e
    · obtain ⟨c, fs', hr⟩ := ih
      rw [e] at hr
      exact ⟨c, fs', by simpa [obsOf] using Crash.Run.emit hw hr⟩
    · have := stop_noobs hk e
      refine ⟨k0, fs, ?_⟩
      show Crash.Run _ _ (o :: obsOf evs) _ _
      rw [this]; exact .emit hw .refl
  | recv hn _ ih =>
    obtain ⟨k0, hw, hk⟩ := pNext_recv hn
    obtain ⟨c, fs', hr⟩ := ih
    rw [hk] at hr
    exact ⟨c, fs', .recv hw hr⟩
  | deliver hn _ ih =>
    obtain ⟨c, fs', hr⟩ := ih
    rw [pNext_deliver hn] at hr
    exact ⟨c, fs', by simpa [obsOf] using hr⟩
  | fail => exact ⟨_, _, by simpa [obsOf] using Crash.Run.refl⟩
  | done => exact ⟨_, _, by simpa [obsOf] using Crash.Run.refl⟩
  | cut => exact ⟨_, _, by simpa [obsOf] using Crash.Run.refl⟩

/-! ## Deliveries come after acknowledgements -/

/-- The states of the protocol while batch `b` is being made durable. -/
def Phase (b : Batch) : Ctl → Prop
  | .markB _ _ b' | .appendO _ _ b' | .syncO _ _ b' | .appendL _ _ b' | .syncL _ _ b' | .ack _ _ b' => b' = b
  | .repairTrunc .. | .repairSync .. | .unmarkB .. | .serve .. | .stop => True
  | _ => False

/-- The invariant: where the machine is, given the events so far. -/
def J : PState → List PEv → Prop
  | .wal _ none _ _, _ => True
  | .wal c (some p) false _, _ =>
    ∃ b, p.batch = some b ∧ ((∃ lo ll, c = .serve lo ll) ∨ ∃ lo ll, c = .begin lo ll b)
  | .wal c (some p) true _, h => ∃ b, p.batch = some b ∧ Phase b c ∧ ∃ pre, h = pre ++ [.obs (.begin b)]
  | .reply p k, h =>
    (∀ b, p.batch = some b → ∃ pre, h = pre ++ [.obs (.begin b), .obs .ack]) ∧ ∀ h', J k h'
  | .failed _, _ | .done, _ => True

theorem acked_snoc {h : List PEv} {e : PEv} (ha : Acked h)
    (he : ∀ p b, e = .deliver p → p.batch = some b → ∃ pre, h = pre ++ [.obs (.begin b), .obs .ack]) :
    Acked (h ++ [e]) := by
  intro pre p post b hs hb
  rcases List.eq_nil_or_concat post with rfl | ⟨post', x, rfl⟩
  · have := List.append_inj' hs rfl
    obtain ⟨rfl, hx⟩ := this
    exact he p b (by simpa using hx) hb
  · have hs' : (pre ++ PEv.deliver p :: post') ++ [x] = h ++ [e] := by simpa using hs.symm
    have := (List.append_inj' hs' rfl).1
    exact ha pre p post' b this.symm hb

theorem recovered_serve {c o r k} (h : walNext c = .emit (.recovered o r) k) : ∃ lo ll, k = .serve lo ll := by
  cases c <;> simp [walNext] at h
  all_goals (obtain ⟨-, rfl⟩ := h; exact ⟨_, _, rfl⟩)

theorem J_call {mk s x k r h} (hJ : J s h) (hn : pNext mk s = .call x k) : J (k r) h := by
  cases s with
  | reply p k => simp [pNext] at hn
  | failed => simp [pNext] at hn
  | done => simp [pNext] at hn
  | wal c pend begun sent =>
    cases sent <;>
    cases pend with
    | none =>
      cases hw : walNext c with
      | call x' k' => simp only [pNext, hw, PAct.call.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn; simp [J]
      | emit o k' =>
        simp only [pNext, hw] at hn
        (repeat' split at hn) <;> simp_all
      | recv k' => simp only [pNext, hw] at hn; (repeat' split at hn) <;> simp_all
      | stop => simp only [pNext, hw] at hn; (repeat' split at hn) <;> simp_all
    | some p =>
      cases begun with
      | false =>
        obtain ⟨b, hb, (⟨lo, ll, rfl⟩ | ⟨lo, ll, rfl⟩)⟩ := hJ <;> simp [pNext, walNext, hb] at hn
      | true =>
        obtain ⟨b, hb, hph, pre, rfl⟩ := hJ
        cases c <;> simp [Phase] at hph <;> simp [pNext, walNext] at hn
        all_goals (try subst hph)
        all_goals (obtain ⟨rfl, rfl⟩ := hn)
        all_goals (cases r <;> simp [J, Phase, hb])

theorem J_emit {mk s o k h} (hJ : J s h) (hn : pNext mk s = .emit o k) : J k (h ++ [.obs o]) := by
  cases s with
  | reply p k => simp [pNext] at hn
  | failed => simp [pNext] at hn
  | done => simp [pNext] at hn
  | wal c pend begun sent =>
    cases sent <;>
    cases pend with
    | none =>
      cases hw : walNext c with
      | call x' k' => simp [pNext, hw] at hn
      | emit o' k' =>
        cases o' with
        | recovered o₁ r₁ =>
          obtain ⟨lo, ll, rfl⟩ := recovered_serve hw
          cases hl : loadedOf c with
          | none => simp [pNext, hw, hl] at hn; obtain ⟨rfl, rfl⟩ := hn; simp [J]
          | some x =>
            obtain ⟨co, cl⟩ := x
            cases hb : (mk co cl).batch with
            | none => simp [pNext, hw, hl, hb] at hn; obtain ⟨rfl, rfl⟩ := hn; simp [J, hb]
            | some b => simp [pNext, hw, hl, hb] at hn; obtain ⟨rfl, rfl⟩ := hn; exact ⟨b, hb, Or.inl ⟨lo, ll, rfl⟩⟩
        | begin b => simp [pNext, hw] at hn; obtain ⟨rfl, rfl⟩ := hn; simp [J]
        | ack => simp [pNext, hw] at hn; obtain ⟨rfl, rfl⟩ := hn; simp [J]
      | recv k' => simp only [pNext, hw] at hn; (repeat' split at hn) <;> simp_all
      | stop => simp only [pNext, hw] at hn; (repeat' split at hn) <;> simp_all
    | some p =>
      cases begun with
      | false =>
        obtain ⟨b, hb, (⟨lo, ll, rfl⟩ | ⟨lo, ll, rfl⟩)⟩ := hJ <;> simp [pNext, walNext, hb] at hn
        obtain ⟨rfl, rfl⟩ := hn
        exact ⟨b, hb, by simp [Phase], h, rfl⟩
      | true =>
        obtain ⟨b, hb, hph, pre, rfl⟩ := hJ
        cases c <;> simp [Phase] at hph <;> simp [pNext, walNext] at hn
        subst hph
        obtain ⟨rfl, rfl⟩ := hn
        refine ⟨fun b' hb' => ⟨pre, ?_⟩, fun _ => by simp [J]⟩
        rw [hb] at hb'; cases hb'; simp

theorem J_recv {mk s b k h} (hJ : J s h) (hn : pNext mk s = .recv b k) : J k h := by
  cases s with
  | reply p k => simp [pNext] at hn
  | failed => simp [pNext] at hn
  | done => simp [pNext] at hn
  | wal c pend begun sent =>
    cases sent <;>
    cases pend with
    | none =>
      cases hw : walNext c with
      | call x' k' => simp [pNext, hw] at hn
      | emit o' k' =>
        simp only [pNext, hw] at hn
        (repeat' split at hn) <;> simp_all
      | recv k' => simp [pNext, hw] at hn
      | stop => simp only [pNext, hw] at hn; (repeat' split at hn) <;> simp_all
    | some p =>
      cases begun with
      | false =>
        obtain ⟨b', hb, (⟨lo, ll, rfl⟩ | ⟨lo, ll, rfl⟩)⟩ := hJ <;> simp [pNext, walNext, hb] at hn
        obtain ⟨rfl, rfl⟩ := hn
        exact ⟨b', hb, Or.inr ⟨lo, ll, rfl⟩⟩
      | true =>
        obtain ⟨b', hb, hph, pre, rfl⟩ := hJ
        cases c <;> simp [Phase] at hph <;> simp [pNext, walNext] at hn
        all_goals (split at hn <;> simp at hn)

theorem acked_run {mk s fs evs} (hr : PRun mk s fs evs) : ∀ h, J s h → Acked h → Acked (h ++ evs) := by
  induction hr with
  | call hn _ _ ih => intro h hJ ha; exact ih h (J_call hJ hn) ha
  | @emit s fs o k evs hn _ ih =>
    intro h hJ ha
    have := ih (h ++ [.obs o]) (J_emit hJ hn) (acked_snoc ha (by intro p b he; cases he))
    simpa using this
  | recv hn _ ih => intro h hJ ha; exact ih h (J_recv hJ hn) ha
  | @deliver s fs p k evs hn _ ih =>
    intro h hJ ha
    cases s with
    | reply p' k' =>
      simp only [pNext, PAct.deliver.injEq] at hn
      obtain ⟨hp, hk'⟩ := hn
      subst hp; subst hk'
      obtain ⟨hb, hk⟩ := hJ
      have := ih (h ++ [.deliver p']) (hk _) (acked_snoc ha (by intro p₁ b he hb₁; cases he; exact hb b hb₁))
      simpa using this
    | wal c pend begun sent =>
      simp only [pNext] at hn
      (repeat' split at hn) <;> simp_all
    | failed => simp [pNext] at hn
    | done => simp [pNext] at hn
  | fail => intro h _ ha; exact acked_snoc ha (by intro p b he; cases he)
  | done => intro h _ ha; simpa using ha
  | cut => intro h _ ha; simpa using ha

theorem deliver_acked {mk fs evs} (h : PRun mk pInit fs evs) : Acked evs := by
  have := acked_run h [] (by simp [pInit, J]) (by intro pre p post b he; simp at he)
  simpa using this

/-! ## Acknowledged batches survive -/

theorem markLast_snoc : ∀ (l : List (Batch × Bool)) (x : Batch × Bool), markLast (l ++ [x]) = l ++ [(x.1, true)]
  | [], _ => rfl
  | [y], x => rfl
  | y :: z :: l, x => by
    have := markLast_snoc (z :: l) x
    simp only [List.cons_append] at this ⊢
    rw [markLast, this]
    intro _ _ _ h; exact absurd h (List.cons_ne_nil _ _)

theorem mem_markLast {b : Batch} : ∀ {l : List (Batch × Bool)}, (b, true) ∈ l → (b, true) ∈ markLast l
  | [], h => h
  | [y], h => by
    simp at h; subst h; simp [markLast]
  | y :: z :: l, h => by
    rw [markLast]
    · rcases List.mem_cons.1 h with e | e
      · exact e ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_markLast e)
    · intro _ _ _ h; exact absurd h (List.cons_ne_nil _ _)

def issueStep (l : List (Batch × Bool)) (o : Obs) : List (Batch × Bool) :=
  match o with
  | .begin b => l ++ [(b, false)]
  | .ack => markLast l
  | .recovered .. => l

theorem issued_eq (h : List Obs) : issued h = h.foldl issueStep [] := rfl

theorem mem_foldl_issue {b : Batch} : ∀ (h : List Obs) {l : List (Batch × Bool)},
    (b, true) ∈ l → (b, true) ∈ h.foldl issueStep l
  | [], _, hl => hl
  | o :: h, l, hl => by
    apply mem_foldl_issue h
    cases o with
    | begin _ => exact List.mem_append_left _ hl
    | ack => exact mem_markLast hl
    | recovered => exact hl

theorem acked_issued (pre mid : List Obs) (b : Batch) :
    (b, true) ∈ issued (pre ++ .begin b :: .ack :: mid) := by
  rw [issued_eq, List.foldl_append]
  simp only [List.foldl_cons]
  apply mem_foldl_issue
  simp [issueStep, markLast_snoc]

theorem allowed_infix {iss : List (Batch × Bool)} {os rs : List Bytes} (h : Allowed iss os rs) {b : Batch}
    (hb : (b, true) ∈ iss) : b.objs <:+: os ∧ b.recs <:+: rs := by
  induction h with
  | nil => simp at hb
  | @snoc iss os rs b' a q p _ hq hp ha _ ih =>
    rcases List.mem_append.1 hb with e | e
    · obtain ⟨h1, h2⟩ := ih e
      exact ⟨h1.trans (List.prefix_append _ _).isInfix, h2.trans (List.prefix_append _ _).isInfix⟩
    · simp at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨rfl, rfl⟩ := ha rfl
      simp only [List.take_length]
      exact ⟨List.IsSuffix.isInfix (List.suffix_append _ _), List.IsSuffix.isInfix (List.suffix_append _ _)⟩

theorem acked_survives {os : List Obs} (h : CliTrace FS.empty os) {b : Batch}
    (pre mid post : List Obs) (objs recs : List Bytes)
    (hos : os = pre ++ .begin b :: .ack :: mid ++ .recovered objs recs :: post) :
    b.objs <:+: objs ∧ b.recs <:+: recs := by
  have := cli_t10 h (pre ++ .begin b :: .ack :: mid) post objs recs (by simp [hos])
  exact allowed_infix this (acked_issued pre mid b)

/-- **A sent reply means a durable landing.** If a server process delivered a
plan with batch `b` (and so sent its reply), every later recovery of the
server's store holds `b` whole. -/
theorem reply_survives {mk fs evs os} (hr : PRun mk pInit fs evs) (ht : CliTrace FS.empty os)
    {p : Plan} {b : Batch} (hp : p.batch = some b) (epre epost : List PEv)
    (he : evs = epre ++ .deliver p :: epost)
    (pre mid post : List Obs) (objs recs : List Bytes)
    (hos : os = pre ++ obsOf evs ++ mid ++ .recovered objs recs :: post) :
    b.objs <:+: objs ∧ b.recs <:+: recs := by
  obtain ⟨pre', rfl⟩ := deliver_acked hr epre p epost b he hp
  subst he
  refine acked_survives ht (pre ++ obsOf pre') (obsOf epost ++ mid) post objs recs ?_
  rw [hos]
  simp [obsOf, List.filterMap_append]

end Mochi.Remote
