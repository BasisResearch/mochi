import Mochi.Hot.BootIx
import Mochi.Hot.TwinCut
import Mochi.Hot.FlagsExt
import Mochi.Hot.PostTab
import Mochi.Hot.PlanT

/-!
# C27-P4: the flags table, built while loading

`bootRows` makes the flags table by replaying the reference store, which on
Cove's store needs more memory than the server has. `loadRows` loads the fast
store as `FState.load` does (`loadRows_fst`) and, at each `land` record, adds
that landing's row from the hot report on the state just loaded, reading an
index it extends landing by landing (`HAcc`) and the change without its ops'
pasts (`lastRowX`). On a store built by `mochi` commands its rows are the
table (`loadRows_eq`): the state after each landing is itself such a store
(`twin_cuts`), so the hot report's row is the reference one there
(`lastRowX_eq`, `lastRow_eq`), and that is the landing's row of the whole
table, which only grew since (`storeOfF_grow`, `stepFlags_append`).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-- The store loaded so far, the index as of its last landing, and the rows. -/
abbrev Boot := FState × HAcc × Array (ChangeId × List Flag)

def bootStep (p : Boot) (r : Record Cli.Hash) : Except String Boot := do
  let st ← FState.replay p.1 r
  match r with
  | .land i =>
    let a := p.2.1.catchUp st
    pure (st, a, p.2.2 ++ (rowOf i (lastRowX st a.L (st.main.size - 1))).toArray)
  | .submit _ => pure (st, p.2.1, p.2.2)

/-- `FState.load`, with the flags table. -/
def loadRows (objBytes logBytes : Bytes) : Except String (FState × List (ChangeId × List Flag)) := do
  let (objs, otail) := readFrames objBytes
  unless otail.isEmpty do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := objs.foldlM (fun s b => (FObjs.put b s).map (·.2)) {}
    | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes logBytes
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  let (st, _, rows) ← rs.foldlM bootStep ({ (default : FState) with objs := os }, {}, #[])
  pure (st, rows.toList)

/-! ## The state is the loaded one -/

theorem bootStep_fst (p : Boot) (r : Record Cli.Hash) :
    (bootStep p r).map (·.1) = FState.replay p.1 r := by
  unfold bootStep
  cases FState.replay p.1 r with
  | error e => rfl
  | ok s => cases r <;> rfl

theorem boot_fst : ∀ (rs : List (Record Cli.Hash)) (p : Boot),
    (rs.foldlM bootStep p).map (·.1) = rs.foldlM FState.replay p.1
  | [], p => rfl
  | r :: rs, p => by
    simp only [List.foldlM_cons]
    have h := bootStep_fst p r
    cases hb : bootStep p r with
    | error e => rw [hb] at h; rw [← h]; rfl
    | ok q => rw [hb] at h; rw [← h]; exact boot_fst rs q

/-- **`loadRows` loads the state `FState.load` does.** -/
theorem loadRows_fst (o l : Bytes) : (loadRows o l).map (·.1) = FState.load o l := by
  unfold loadRows FState.load
  rcases readFrames o with ⟨objs, otail⟩
  rcases readRecords Codec.bytes l with ⟨rs, ok⟩
  simp only [bind, Except.bind, pure, Except.pure]
  cases otail.isEmpty <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rfl
  cases objs.foldlM (fun s b => (FObjs.put b s).map (·.2)) {} with
  | none => rfl
  | some os =>
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rfl
  cases rs with
  | none => rfl
  | some rs1 =>
  dsimp only
  have := boot_fst rs1 ({ (default : FState) with objs := os }, {}, #[])
  cases hq : rs1.foldlM bootStep ({ (default : FState) with objs := os }, {}, #[]) with
  | error e => rw [hq] at this; exact this
  | ok q => rw [hq] at this; exact this

/-! ## The rows are the table -/

theorem replay_main_submit {s s' : FState} {h : Cli.Hash} (hr : FState.replay s (.submit h) = .ok s') :
    s'.main = s.main := by
  unfold FState.replay at hr
  cases hg : FObjs.getObj cobjC s.objs h with
  | none => simp [hg] at hr
  | some o =>
    simp only [hg] at hr
    cases hs : FState.submit o s with
    | none => simp [hs] at hr
    | some s1 =>
      simp only [hs] at hr
      cases hr
      exact (submit_facts hs).main

theorem replay_main_land {s s' : FState} {i : ChangeId} (hr : FState.replay s (.land i) = .ok s') :
    s'.main = s.main.push i := by
  simp only [FState.replay] at hr
  cases hl : FState.land i s with
  | none => simp [hl] at hr
  | some s1 =>
    simp only [hl] at hr
    cases hr
    obtain ⟨o, -, -, -, rfl⟩ := FState.land_facts hl
    rfl

/-- The row of a landing, from the state just after it, is its row in the
table of any store built by `mochi` commands that grew from that state. -/
theorem row_cut {d rd d' rd' : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    (t' : Twin d' rd') {st' : FState} (hl' : FState.load d'.objs d'.log = .ok st') (g : Grow st' st)
    {X : HotL} (hX : X.Agree st') {k : Nat} (hk : k + 1 = st'.main.size) :
    lastRowX st' X k = stepFlags (storeOf st) (mainOf st) k := by
  have hk' : k + 1 = (mainOf st').length := by unfold mainOf; simpa using hk
  rw [lastRowX_eq t' hl' hX hk', lastRow_eq t' hl' hk']
  obtain ⟨st₁, cs₁, hl₁, -, -, I₁, -, -⟩ := twin_inv t'
  rw [hl'] at hl₁; cases hl₁
  obtain ⟨T, hT⟩ := storeOfF_grow I₁.g g
  obtain ⟨X, hX'⟩ := g.main
  obtain ⟨cs, -, hb, -, -, hS, hM⟩ := storeOf_twin t' hl'
  obtain ⟨cs2, -, hb2, -, -, hS2, -⟩ := storeOf_twin h hl
  obtain ⟨hinv, hord⟩ := built_inv hb
  have hST : storeOf st = storeOf st' ++ T := hT
  have hMX : mainOf st = mainOf st' ++ X := by unfold mainOf; rw [hX']
  have hids : ((storeOf st' ++ T).map (·.id)).Nodup := by
    rw [← hST, hS2]; exact (built_inv hb2).1.ids
  have hcl : ∀ c ∈ storeOf st', ∀ d ∈ c.deps, ∃ c' ∈ storeOf st', c'.id = d := by
    rw [hS]; exact built_depsIn hb
  have hMn : (mainOf st').Nodup := by rw [hM]; exact hinv.main
  have hin : ∀ x ∈ mainOf st', ∃ c ∈ storeOf st', c.id = x := by
    rw [hS, hM]; exact hinv.mainIn
  have hord' : ∀ j (hj : j < (mainOf st').length), ∀ c ∈ storeOf st', c.id = (mainOf st')[j] →
      ∀ d ∈ c.deps, d ∈ (mainOf st').take j := by
    intro j hj c hc hcj d hd
    have hj' : j < cs.store.repo.main.length := by rw [← hM]; exact hj
    have hc' : c ∈ cs.store.repo.store := by rw [← hS]; exact hc
    have hcj' : cs.store.repo.main[j] = c.id := by
      rw [hcj]; simp only [hM]
    have := hord c hc' j hj' hcj' d hd
    rw [hM]; exact this
  have hkl : k < (mainOf st').length := by omega
  rw [hST, hMX, ← stepFlags_take (M := mainOf st' ++ X) (m := (mainOf st').length) hkl,
    List.take_left' rfl, stepFlags_append hkl hids hcl hMn hin hord']

@[elab_as_elim] theorem snoc_induct {α} {motive : List α → Prop} (nil : motive [])
    (append_singleton : ∀ l a, motive l → motive (l ++ [a])) (l : List α) : motive l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons a t ih => rw [List.reverse_cons]; exact append_singleton _ a ih

/-- After any prefix `P` of the log of a store built by `mochi` commands, the
fold has the state loaded so far, an index right for a state it grew from, and
the table's rows for the landings so far. -/
theorem boot_prefix {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    {os : FObjs} (hfold : st.log.foldlM FState.replay { (default : FState) with objs := os } = .ok st)
    (hos : st.objs = os) :
    ∀ (P Q : List (Record Cli.Hash)), P ++ Q = st.log →
      ∃ sj a R, P.foldlM bootStep ({ (default : FState) with objs := os }, {}, #[]) = .ok (sj, a, R) ∧
        P.foldlM FState.replay { (default : FState) with objs := os } = .ok sj ∧
        (∃ c, GInv c ∧ a.Good c ∧ Grow c sj) ∧ Grow sj st ∧
        R.toList = flagTab (storeOf st) ((mainOf st).take sj.main.size) := by
  intro P
  induction P using snoc_induct with
  | nil =>
    intro Q _
    refine ⟨_, {}, #[], rfl, rfl, ⟨_, (FState.inv_empty.g).withObjs os, HAcc.good_empty rfl rfl,
      Grow.refl _⟩, grow_replays _ hfold, ?_⟩
    show [] = flagTab (storeOf st) ((mainOf st).take 0)
    simp [flagTab]
  | append_singleton P r ih =>
    intro Q hPQ
    obtain ⟨sj, a, R, hb, hr, ⟨c, Ic, Gc, gc⟩, gj, hR⟩ := ih (r :: Q) (by rw [← hPQ]; simp)
    have hsplit := hfold
    rw [← hPQ, List.append_assoc, List.foldlM_append, hr] at hsplit
    simp only [bind, Except.bind, List.singleton_append, List.foldlM_cons] at hsplit
    cases hs : FState.replay sj r with
    | error e => rw [hs] at hsplit; cases hsplit
    | ok s' =>
    rw [hs] at hsplit
    have gs' : Grow s' st := grow_replays Q hsplit
    have hr' : (P ++ [r]).foldlM FState.replay { (default : FState) with objs := os } = .ok s' := by
      rw [List.foldlM_append, hr]; simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil, hs]; rfl
    have gcs : Grow c s' := gc.trans (grow_replay hs).1
    cases r with
    | submit hh =>
      refine ⟨s', a, R, ?_, hr', ⟨c, Ic, Gc, gcs⟩, gs', ?_⟩
      · rw [List.foldlM_append, hb]
        simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil, bootStep, hs]
        rfl
      · rw [hR, replay_main_submit hs]
    | land i =>
      have hm := replay_main_land hs
      -- the state after this landing is a store built by `mochi` commands
      have hn : st.log[P.length]? = some (.land i) := by rw [← hPQ]; simp
      obtain ⟨d', rd', t', st', hl', hlog, hobj⟩ := twin_cuts h st hl P.length i hn
      obtain ⟨os'', rs'', -, hp'', hr'', hf''⟩ := load_ok hl'
      obtain ⟨os3, rs3, hp3, hr3, hlog3, hobj3⟩ := load_log hl'
      have hrs : rs'' = P ++ [.land i] := by
        rw [hr''] at hr3; cases hr3
        rw [← hlog3, hlog, ← hPQ]
        simp [List.take_append, List.take_of_length_le]
      have hos'' : st'.objs = os'' := by
        have := (replays_withObjs rs'' hf'' (os := os'') (fun _ _ h => h)).2
        exact this
      have hsub : ∀ h v, os''.get h = some v → os.get h = some v := by
        intro h v hv; rw [← hos]; exact hobj h v (by rw [hos'']; exact hv)
      have hw := (replays_withObjs rs'' hf'' (os := os) hsub).1
      rw [hrs] at hw
      have hcut : s' = { st' with objs := os } := by
        have : (P ++ [Record.land i]).foldlM FState.replay { (default : FState) with objs := os } =
            .ok { st' with objs := os } := hw
        rw [hr'] at this; cases this; rfl
      subst hcut
      obtain ⟨st₁, -, hl₁, -, -, I', -, -⟩ := twin_inv t'
      rw [hl'] at hl₁; cases hl₁
      have G' : (a.catchUp { st' with objs := os }).Good { st' with objs := os } :=
        HAcc.catchUp_good Ic gcs Gc
      refine ⟨{ st' with objs := os }, a.catchUp { st' with objs := os },
        R ++ (rowOf i (lastRowX { st' with objs := os } (a.catchUp { st' with objs := os }).L
          (({ st' with objs := os } : FState).main.size - 1))).toArray,
        ?_, hr', ⟨_, I'.g.withObjs os, G', Grow.refl _⟩, gs', ?_⟩
      · rw [List.foldlM_append, hb]
        simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil, bootStep, hs]
        rfl
      · -- the new row
        have hk : st'.main.size - 1 + 1 = st'.main.size := by
          have : ({ st' with objs := os } : FState).main.size = sj.main.size + 1 := by rw [hm]; simp
          simp only at this; omega
        have hrow : lastRowX { st' with objs := os } (a.catchUp { st' with objs := os }).L (st'.main.size - 1) =
            stepFlags (storeOf st) (mainOf st) (st'.main.size - 1) :=
          row_cut h hl t' hl' ⟨gs'.ord, gs'.main, gs'.chg, gs'.anc, gs'.tids, gs'.lops⟩
            ⟨G'.agree.ix, G'.agree.spos, G'.agree.mpos, G'.agree.lin⟩ hk
        obtain ⟨X, hX⟩ := gs'.main
        have hpre : (mainOf st).take st'.main.size = st'.main.toList := by
          unfold mainOf; rw [hX]; simp
        have hpre' : (mainOf st).take sj.main.size = sj.main.toList := by
          have h2 : st'.main.toList = sj.main.toList ++ [i] := by
            have := hm; simp only at this; rw [this]; simp
          unfold mainOf; rw [hX, h2]
          simp
        simp only [Array.toList_append, hR, hpre']
        have hsz : ({ st' with objs := os } : FState).main.size = st'.main.size := rfl
        rw [hsz, hpre]
        have h2 : st'.main.toList = sj.main.toList ++ [i] := by
          have := hm; simp only at this; rw [this]; simp
        rw [h2, flagTab_snoc, hrow]
        congr 2
        · have : sj.main.toList.length = st'.main.size - 1 := by
            rw [← Array.length_toList, h2]; simp
          rw [← this]
          rw [← stepFlags_take (M := mainOf st) (m := st'.main.size) (by omega), hpre, h2]

/-- **On a store built by `mochi` commands, `loadRows` loads the state and the
flags table.** -/
theorem loadRows_eq {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st) :
    loadRows d.objs d.log = .ok (st, flagTab (storeOf st) (mainOf st)) := by
  obtain ⟨os, rs, hto, hp, hrr, hf⟩ := load_ok hl
  obtain ⟨-, -, -, -, hlog, hobj⟩ := load_log hl
  have hrs : st.log = rs := by
    obtain ⟨os2, rs2, hp2, hr2, hl2, -⟩ := load_log hl
    rw [hrr] at hr2; cases hr2; exact hl2
  have hos : st.objs = os := by
    obtain ⟨os2, rs2, hp2, hr2, -, ho2⟩ := load_log hl
    rw [hp] at hp2; cases hp2; exact ho2
  rw [← hrs] at hf
  obtain ⟨sj, a, R, hb, hr, -, -, hR⟩ := boot_prefix h hl hf hos st.log [] (by simp)
  rw [hf] at hr; cases hr
  unfold loadRows
  rw [← List.isEmpty_iff] at hto
  simp only [hto, hrr, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  unfold putAll at hp
  rw [hp]
  simp only [← hrs, hb, hR]
  unfold mainOf
  rw [List.take_of_length_le (by simp)]

end Mochi.Impl.Agent
