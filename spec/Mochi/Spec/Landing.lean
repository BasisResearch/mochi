import Mochi.Spec.History

/-!
# Level B: landing (main, read sets, gates)

`main` is the only mutable state (G3): a log of landed change ids, extended
by one compare-and-swap per landing. A change is *stale* when a change it
did not see wrote a path it read. Stale changes still land (merges never
block, G5) but are flagged, so staleness is never silent (G4, S1).
-/

namespace Mochi

variable {R : Registry}

structure Repo (R : Registry) where
  /-- G1: every change ever submitted, immutable, append-only. -/
  store : List (Change R)
  /-- G3: the landing log. -/
  main : List ChangeId

def Repo.landed (r : Repo R) : List (Change R) :=
  r.store.filter (fun c => c.id ∈ r.main)

def Repo.content (r : Repo R) (p : Path) : (R.kindOf p).View := view r.landed p

/-- `c'` landed, `c` did not see it, and it wrote something `c` read. -/
def Stale (r : Repo R) (c : Change R) : Prop :=
  ∃ c' ∈ r.landed, ¬ InPast r.store c.id c'.id ∧ c'.id ≠ c.id ∧
    ∃ p ∈ c.reads, p ∈ c'.writes

inductive Flag where
  | clean
  | conflicted
  | stale
  deriving DecidableEq

/-- A gate judges the content main would have. Facts (Lean theorems,
axioms, approvals) enter through the gate. -/
abbrev Gate (R : Registry) := Repo R → Repo R → Prop

inductive Step (g : Gate R) : Repo R → Repo R → Prop
  /-- submit: a change enters the store (no effect on main). -/
  | submit {r} (c : Change R) (fresh : c.id ∉ r.store.map (·.id)) :
      Step g r { r with store := r.store ++ [c] }
  /-- land: CAS main from `r.main` to `r.main ++ [c.id]` if the gate allows. -/
  | land {r} (c : Change R) (hc : c ∈ r.store) (hn : c.id ∉ r.main)
      (deps : ∀ d ∈ c.deps, d ∈ r.main)
      (ok : g r { r with main := r.main ++ [c.id] }) :
      Step g r { r with main := r.main ++ [c.id] }

/-- Runs of the system: any number of steps. -/
inductive Run (g : Gate R) : Repo R → Repo R → Prop
  | refl (r) : Run g r r
  | step {a b c} : Step g a b → Run g b c → Run g a c

/-- Landing `c` on `r` leaves a conflict at a path `c` writes. -/
def Conflicted (r : Repo R) (c : Change R) : Prop :=
  ∃ p ∈ c.writes, ¬ (R.kindOf p).Clean (({ r with main := r.main ++ [c.id] } : Repo R).content p)

/-- G4: the flags a landing of `c` on `r` records. A change can be both stale
and conflicted, so a landing records a list of flags; `clean` means neither. -/
structure FlagsOK (r : Repo R) (c : Change R) (fs : List Flag) : Prop where
  stale : Flag.stale ∈ fs ↔ Stale r c
  conflicted : Flag.conflicted ∈ fs ↔ Conflicted r c
  clean : Flag.clean ∈ fs ↔ ¬ Stale r c ∧ ¬ Conflicted r c

/-- The flags, computed by deciding `Stale` and `Conflicted`. -/
def flagsOf (r : Repo R) (c : Change R) [Decidable (Stale r c)] [Decidable (Conflicted r c)] :
    List Flag :=
  (if Stale r c then [.stale] else []) ++ (if Conflicted r c then [.conflicted] else []) ++
    (if ¬ Stale r c ∧ ¬ Conflicted r c then [.clean] else [])

theorem FlagsOK.ofDecide (r : Repo R) (c : Change R) [Decidable (Stale r c)]
    [Decidable (Conflicted r c)] : FlagsOK r c (flagsOf r c) := by
  unfold flagsOf
  by_cases hs : Stale r c <;> by_cases hk : Conflicted r c <;> simp [hs, hk] <;> constructor <;>
    simp [hs, hk]

/-- A landing record: which change landed, and its flags. -/
structure Landing (R : Registry) where
  change : Change R
  flags : List Flag

/-- T2 at Level B: two repos with the same store and the same *set* of landed
ids have the same content, whatever the landing order. -/
theorem content_order_independent (r₁ r₂ : Repo R) (hs : r₁.store = r₂.store)
    (hm : ∀ i, i ∈ r₁.main ↔ i ∈ r₂.main) (p : Path) :
    r₁.content p = r₂.content p := by
  apply view_congr
  intro c
  simp [Repo.landed, hs, hm]

/-- S1: if `c` was not stale when it landed, then every path it read has the
same content on main just before it landed as in `c`'s own causal past.
`c` ran on the state it observed. -/
theorem serializable {r : Repo R} (c : Change R) (hn : c.id ∉ r.main)
    (past : List (Change R))
    (hpast : ∀ c', c' ∈ past ↔ c' ∈ r.store ∧ InPast r.store c.id c'.id)
    (hsub : ∀ c' ∈ past, c'.id ∈ r.main)
    (fresh : ¬ Stale r c) :
    ∀ p ∈ c.reads, r.content p = view past p := by
  intro p hp
  apply view_congr_ops
  intro o
  simp only [opsAt, List.mem_flatMap, Repo.landed, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c', ⟨hs, hm⟩, ho⟩
    refine ⟨c', ?_, ho⟩
    rw [hpast]
    refine ⟨hs, ?_⟩
    apply Classical.byContradiction
    intro hnp
    apply fresh
    refine ⟨c', ?_, hnp, ?_, p, hp, Change.writes_of_opsAt ho⟩
    · simp [Repo.landed, hs, hm]
    · intro he; exact hn (he ▸ hm)
  · rintro ⟨c', hc', ho⟩
    have := (hpast c').1 hc'
    exact ⟨c', ⟨this.1, hsub c' hc'⟩, ho⟩

/-! ## T11: the op log and undo

Every operation is recorded in an append-only op log, with the value of
`main` after it. Flags are log data: a landing's entry carries them. Undo is
jj's `op restore`: `restore k` sets `main` back to the value recorded in log
entry `k`, and is itself an op, so it is recorded and can be undone in turn.
A restore changes content, so it passes the gate like a landing. The store
is untouched, so nothing submitted is ever lost.
-/

inductive LogOp where
  | init
  | submit (id : ChangeId)
  | land (id : ChangeId) (flags : List Flag)
  | restore (k : Nat)

structure LogEntry where
  op : LogOp
  /-- `main` after the op. -/
  main : List ChangeId

structure LRepo (R : Registry) where
  repo : Repo R
  log : List LogEntry

def LRepo.init : LRepo R := ⟨⟨[], []⟩, [⟨.init, []⟩]⟩

inductive LStep (g : Gate R) : LRepo R → LRepo R → Prop
  | submit {r : LRepo R} (c : Change R) (fresh : c.id ∉ r.repo.store.map (·.id)) :
      LStep g r ⟨{ r.repo with store := r.repo.store ++ [c] },
        r.log ++ [⟨.submit c.id, r.repo.main⟩]⟩
  | land {r : LRepo R} (c : Change R) (hc : c ∈ r.repo.store) (hn : c.id ∉ r.repo.main)
      (deps : ∀ d ∈ c.deps, d ∈ r.repo.main)
      (ok : g r.repo { r.repo with main := r.repo.main ++ [c.id] })
      (fs : List Flag) (hf : FlagsOK r.repo c fs) :
      LStep g r ⟨{ r.repo with main := r.repo.main ++ [c.id] },
        r.log ++ [⟨.land c.id fs, r.repo.main ++ [c.id]⟩]⟩
  | restore {r : LRepo R} (k : Nat) (hk : k < r.log.length)
      (ok : g r.repo { r.repo with main := r.log[k].main }) :
      LStep g r ⟨{ r.repo with main := r.log[k].main },
        r.log ++ [⟨.restore k, r.log[k].main⟩]⟩

inductive LRun (g : Gate R) : LRepo R → LRepo R → Prop
  | refl (r) : LRun g r r
  | step {a b c} : LStep g a b → LRun g b c → LRun g a c

/-- Undo restores the entry before the last one: the state before the last op. -/
def LRepo.undoIdx (r : LRepo R) : Nat := r.log.length - 2

/-- The op-log invariant: the last entry records the current `main`, and every
recorded `main` names submitted changes. -/
structure LInv (r : LRepo R) : Prop where
  ids : (r.repo.store.map (·.id)).Nodup
  last : ∃ e, r.log.getLast? = some e ∧ e.main = r.repo.main
  sub : ∀ e ∈ r.log, ∀ i ∈ e.main, i ∈ r.repo.store.map (·.id)

theorem LInv.init : LInv (LRepo.init : LRepo R) where
  ids := List.nodup_nil
  last := ⟨_, rfl, rfl⟩
  sub := by
    intro e he i hi
    rw [List.mem_singleton.1 he] at hi
    exact absurd hi List.not_mem_nil

theorem LInv.main_sub {r : LRepo R} (I : LInv r) : ∀ i ∈ r.repo.main, i ∈ r.repo.store.map (·.id) := by
  obtain ⟨e, he, hm⟩ := I.last
  intro i hi
  exact I.sub e (List.mem_of_getLast? he) i (hm ▸ hi)

theorem ids_append {S : List (Change R)} {c : Change R} (h : (S.map (·.id)).Nodup)
    (fresh : c.id ∉ S.map (·.id)) : ((S ++ [c]).map (·.id)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨h, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
  intro a ha b hb e
  rw [List.map_singleton, List.mem_singleton] at hb
  exact fresh (hb ▸ e ▸ ha)

/-- Submitting a change that is not on `main` leaves the landed set alone. -/
theorem landed_submit {r : Repo R} {c : Change R} (hn : c.id ∉ r.main) :
    ({ r with store := r.store ++ [c] } : Repo R).landed = r.landed := by
  show (r.store ++ [c]).filter _ = r.store.filter _
  rw [List.filter_append, List.filter_cons, List.filter_nil]
  simp [hn]

theorem LStep.inv {g : Gate R} {r r' : LRepo R} (I : LInv r) (st : LStep g r r') : LInv r' := by
  cases st with
  | submit c fresh =>
    refine ⟨ids_append I.ids fresh, ⟨_, List.getLast?_concat .., rfl⟩, ?_⟩
    intro e he i hi
    show i ∈ (r.repo.store ++ [c]).map (·.id)
    rw [List.map_append]
    apply List.mem_append_left
    rcases List.mem_append.1 he with he | he
    · exact I.sub e he i hi
    · rw [List.mem_singleton.1 he] at hi; exact I.main_sub i hi
  | land c hc _ _ _ fs _ =>
    refine ⟨I.ids, ⟨_, List.getLast?_concat .., rfl⟩, ?_⟩
    intro e he i hi
    rcases List.mem_append.1 he with he | he
    · exact I.sub e he i hi
    · rw [List.mem_singleton.1 he] at hi
      rcases List.mem_append.1 hi with hi | hi
      · exact I.main_sub i hi
      · rw [List.mem_singleton.1 hi]; exact List.mem_map_of_mem hc
  | restore k hk _ =>
    refine ⟨I.ids, ⟨_, List.getLast?_concat .., rfl⟩, ?_⟩
    intro e he i hi
    rcases List.mem_append.1 he with he | he
    · exact I.sub e he i hi
    · rw [List.mem_singleton.1 he] at hi; exact I.sub _ (List.getElem_mem hk) i hi

theorem LRun.inv {g : Gate R} {r r' : LRepo R} (I : LInv r) (run : LRun g r r') : LInv r' := by
  induction run with
  | refl => exact I
  | step st _ ih => exact ih (st.inv I)

/-- Every logged step is a Level B step, or a gated restore of a recorded
`main` that leaves the store alone. -/
theorem LStep.repo_step {g : Gate R} {r r' : LRepo R} (st : LStep g r r') :
    Step g r.repo r'.repo ∨
      (r'.repo.store = r.repo.store ∧ (∃ e ∈ r.log, r'.repo.main = e.main) ∧ g r.repo r'.repo) := by
  cases st with
  | submit c fresh => exact .inl (.submit c fresh)
  | land c hc hn deps ok => exact .inl (.land c hc hn deps ok)
  | restore k hk ok => exact .inr ⟨rfl, ⟨_, List.getElem_mem hk, rfl⟩, ok⟩

/-- Every Level B step can be logged (landings with their `FlagsOK` flags). -/
theorem Step.logged {g : Gate R} {r r' : Repo R} (st : Step g r r') (log : List LogEntry) :
    ∃ e, LStep g ⟨r, log⟩ ⟨r', log ++ [e]⟩ := by
  cases st with
  | submit c fresh => exact ⟨_, .submit (r := ⟨r, log⟩) c fresh⟩
  | land c hc hn deps ok =>
    classical
    exact ⟨_, .land (r := ⟨r, log⟩) c hc hn deps ok _ (FlagsOK.ofDecide r c)⟩

/-- G1/T11: nothing is lost. The op log and the store only grow. -/
theorem LRun.prefix {g : Gate R} {r r' : LRepo R} (run : LRun g r r') :
    r.log <+: r'.log ∧ r.repo.store <+: r'.repo.store := by
  induction run with
  | refl => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | step st _ ih =>
    refine ⟨List.IsPrefix.trans ?_ ih.1, List.IsPrefix.trans ?_ ih.2⟩ <;>
      cases st <;> first | exact List.prefix_append _ _ | exact List.prefix_refl _

/-- T11: right after any op, undo's target is the `main` from before the op,
and restoring it gives back the content from before the op at every path. -/
theorem undo_restores {g : Gate R} {r r' : LRepo R} (I : LInv r) (st : LStep g r r') :
    ∃ h : r'.undoIdx < r'.log.length, r'.log[r'.undoIdx].main = r.repo.main ∧
      ∀ p, ({ r'.repo with main := r'.log[r'.undoIdx].main } : Repo R).content p =
        r.repo.content p := by
  obtain ⟨e, he, hm⟩ := I.last
  have hlen : r.log.length - 1 < r.log.length := by
    have := List.length_pos_of_mem (List.mem_of_getLast? he); omega
  have hlast : r.log[r.log.length - 1] = e := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlen] at he
    exact Option.some.inj he
  have key : ∀ x : LogEntry, ∃ h : (r.log ++ [x]).length - 2 < (r.log ++ [x]).length,
      (r.log ++ [x])[(r.log ++ [x]).length - 2].main = r.repo.main := by
    intro x
    have h2 : (r.log ++ [x]).length - 2 = r.log.length - 1 := by
      rw [List.length_append, List.length_singleton]; omega
    refine ⟨by rw [List.length_append]; omega, ?_⟩
    simp only [h2]
    rw [List.getElem_append_left hlen, hlast, hm]
  cases st with
  | submit c fresh =>
    obtain ⟨h, hx⟩ := key ⟨.submit c.id, r.repo.main⟩
    refine ⟨h, hx, fun p => ?_⟩
    unfold LRepo.undoIdx Repo.content
    simp only at hx ⊢
    rw [hx, landed_submit (fun hi => fresh (I.main_sub _ hi))]
  | land c hc hn deps ok fs hf =>
    obtain ⟨h, hx⟩ := key ⟨.land c.id fs, r.repo.main ++ [c.id]⟩
    exact ⟨h, hx, fun p => by unfold LRepo.undoIdx; simp only at hx ⊢; rw [hx]⟩
  | restore k hk ok =>
    obtain ⟨h, hx⟩ := key ⟨.restore k, r.log[k].main⟩
    exact ⟨h, hx, fun p => by unfold LRepo.undoIdx; simp only at hx ⊢; rw [hx]⟩

/-- Flags are determined: two flag lists that both satisfy `FlagsOK` agree on
every flag. -/
theorem FlagsOK.unique {r : Repo R} {c : Change R} {fs fs' : List Flag}
    (h : FlagsOK r c fs) (h' : FlagsOK r c fs') (f : Flag) : f ∈ fs ↔ f ∈ fs' := by
  cases f
  · exact h.clean.trans h'.clean.symm
  · exact h.conflicted.trans h'.conflicted.symm
  · exact h.stale.trans h'.stale.symm

end Mochi
