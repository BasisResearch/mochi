import Mochi.Impl.Agent.Cli

/-!
# D17: the landing check's state before the landing

`priorLanding` recognises a landing P4 rewrote by redoing P4 on the state just
before it (`preSt`: a replay of the log before it). The landing check holds
that state already, `st`, the state the landing was planned on; it passes it
for the new change (`preHint`). `priorLandingW_hint`: with `st` loaded and
`st2 = st.extend xs ys`, the check finds what `priorLanding st2` finds:
`preSt st2 cid` is `st` with `st2`'s objects (the log before the batch is
`st`'s, and replay reads objects only by hash, `replays_withObjs`), and P4 and
the base do not read the objects.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

theorem replay_log {s s' : FState} {r : Record Cli.Hash} (h : FState.replay s r = .ok s') :
    s'.log = s.log ++ [r] := by
  cases r with
  | submit hh =>
    unfold FState.replay at h
    cases hg : FObjs.getObj cobjC s.objs hh with
    | none => simp [hg] at h
    | some o =>
      simp only [hg] at h
      cases hs : FState.submit o s with
      | none => simp [hs] at h
      | some s1 => simp only [hs] at h; cases h; rfl
  | land c =>
    simp only [FState.replay] at h
    cases hl : FState.land c s with
    | none => simp [hl] at h
    | some s1 => simp only [hl] at h; cases h; rfl

theorem replays_log : ∀ (rs : List (Record Cli.Hash)) {s s' : FState},
    rs.foldlM FState.replay s = .ok s' → s'.log = s.log ++ rs
  | [], s, s', h => by cases h; simp
  | r :: rs, s, s', h => by
    simp only [List.foldlM_cons] at h
    cases h1 : FState.replay s r with
    | error e => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      rw [replays_log rs h, replay_log h1]
      simp

/-- A loaded state is the replay of its own log on its own objects. -/
theorem load_self {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) :
    st.log.foldlM FState.replay { (default : FState) with objs := st.objs } = .ok st := by
  obtain ⟨os, rs, -, -, -, hf⟩ := load_ok h
  have hlog := replays_log rs hf
  have ho := (replays_withObjs rs hf (os := os) (fun _ _ hv => hv)).2
  simp only at hlog ho
  have hl : st.log = rs := by rw [hlog]; rfl
  rw [hl, ho]
  exact hf

theorem extend_facts {st st2 : FState} {xs ys : List Bytes} (h : st.extend xs ys = .ok st2) :
    (∃ rs, st2.log = st.log ++ rs) ∧ ∀ hh v, st.objs.get hh = some v → st2.objs.get hh = some v := by
  unfold FState.extend at h
  cases hos : xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) st.objs with
  | none => simp [hos] at h
  | some os =>
    simp only [hos] at h
    cases hrs : ys.mapM (Record.codec Codec.bytes).decode with
    | none => simp [hrs] at h
    | some rs =>
      simp only [hrs] at h
      have hlog := replays_log rs h
      have ho := (replays_withObjs rs h (os := os) (fun _ _ hv => hv)).2
      refine ⟨⟨rs, by rw [hlog]⟩, ?_⟩
      intro hh v hv
      rw [ho]
      exact foldPut_mono xs hos hh v hv

theorem p4LandedOn_objs (st : FState) (s0 : FState) (X : FObjs) (i : ChangeId) (b : Base)
    (files : List (List String × Bytes)) :
    p4LandedOn st (some { s0 with objs := X }) i b files = p4LandedOn st (some s0) i b files := rfl

theorem preSt_hint {o l : Bytes} {st st2 : FState} (hl : FState.load o l = .ok st)
    {xs ys : List Bytes} (he : st.extend xs ys = .ok st2) {cid : ChangeId} {x y : Record Cli.Hash}
    (hn : st.log.any (isLandOf cid) = false) (hd : st2.log.drop st.log.length = [x, y])
    (hy : isLandOf cid y = true) (hx : isLandOf cid x = false) :
    preSt st2 cid = some { st with objs := st2.objs } := by
  obtain ⟨⟨rs, hlog⟩, hm⟩ := extend_facts he
  have hrs : rs = [x, y] := by rw [hlog] at hd; simpa using hd
  subst hrs
  unfold preSt
  rw [hlog, List.findIdx?_append]
  have hnone : st.log.findIdx? (isLandOf cid) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro r hr
    have := List.any_eq_false.1 hn r hr
    simpa using this
  rw [hnone]
  simp only [List.findIdx?_cons, hx, hy, Option.none_or, List.findIdx?_nil]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
  rw [show (0 + 1 + 1 - 1 + st.log.length : Nat) = st.log.length + 1 by omega]
  simp only [List.take_left']
  have := (replays_withObjs st.log (load_self hl) (os := st2.objs) hm).1
  rw [this]
  rfl

/-- **The check's hint is `preSt`**, as far as P4 reads it. -/
theorem p4LandedOn_hint {o l : Bytes} {st st2 : FState} (hl : FState.load o l = .ok st)
    {xs ys : List Bytes} (he : st.extend xs ys = .ok st2) (cid i : ChangeId) (b : Base)
    (files : List (List String × Bytes)) :
    p4LandedOn st2 (preHint st st2 cid i) i b files = p4LandedOn st2 (preSt st2 i) i b files := by
  unfold preHint
  split
  · next x y hd =>
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨rfl, hn⟩, hy, hx⟩ := hc
      rw [preSt_hint hl he hn hd hy hx]
      exact (p4LandedOn_objs st2 st st2.objs i b files).symm
    · rfl
  · simp

theorem priorLandingW_hint {o l : Bytes} {st st2 : FState} (hl : FState.load o l = .ok st)
    {xs ys : List Bytes} (he : st.extend xs ys = .ok st2) (cid : ChangeId) (ag it : String) (b : Base)
    (files : List (List String × Bytes)) :
    priorLandingW st2 (preHint st st2 cid) ag it b files = priorLanding st2 ag it b files := by
  unfold priorLanding priorLandingW
  simp only [p4LandedOn_hint hl he]

/-! ## The hint for a batch with a mode change after the landing (C27-R-modes-land) -/

/-- `preSt_hint` where the batch appends more records after the landing's two:
they come after `cid`'s `land`, so they move neither its index nor the replay
before it. -/
theorem preSt_hint2 {o l : Bytes} {st st3 : FState} (hl : FState.load o l = .ok st)
    {xs ys : List Bytes} (he : st.extend xs ys = .ok st3) {cid : ChangeId} {x y : Record Cli.Hash}
    {rest : List (Record Cli.Hash)} (hn : st.log.any (isLandOf cid) = false)
    (hd : st3.log.drop st.log.length = x :: y :: rest)
    (hy : isLandOf cid y = true) (hx : isLandOf cid x = false) :
    preSt st3 cid = some { st with objs := st3.objs } := by
  obtain ⟨⟨rs, hlog⟩, hm⟩ := extend_facts he
  have hrs : rs = x :: y :: rest := by rw [hlog] at hd; simpa using hd
  subst hrs
  unfold preSt
  rw [hlog, List.findIdx?_append]
  have hnone : st.log.findIdx? (isLandOf cid) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro r hr
    have := List.any_eq_false.1 hn r hr
    simpa using this
  rw [hnone]
  simp only [List.findIdx?_cons, hx, hy, Option.none_or]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
  rw [show (0 + 1 + 1 - 1 + st.log.length : Nat) = st.log.length + 1 by omega]
  simp only [List.take_left']
  have := (replays_withObjs st.log (load_self hl) (os := st3.objs) hm).1
  rw [this]
  rfl

/-- **The check's hint is `preSt`** on the batch's final state, as far as P4 reads it. -/
theorem p4LandedOn_hint2 {o l : Bytes} {st st3 : FState} (hl : FState.load o l = .ok st)
    {xs ys : List Bytes} (he : st.extend xs ys = .ok st3) (cid i : ChangeId) (b : Base)
    (files : List (List String × Bytes)) :
    p4LandedOn st3 (preHint2 st st3 cid i) i b files = p4LandedOn st3 (preSt st3 i) i b files := by
  unfold preHint2
  split
  · next x y rest hd =>
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨rfl, hn⟩, hy, hx⟩ := hc
      rw [preSt_hint2 hl he hn hd hy hx]
      exact (p4LandedOn_objs st3 st st3.objs i b files).symm
    · rfl
  · simp

/-- **The landing check with the hint, on a batch with a mode change**: the same
landing the replay would find. -/
theorem priorLandingW_hint2 {o l : Bytes} {st st3 : FState} (hl : FState.load o l = .ok st)
    {xs ys : List Bytes} (he : st.extend xs ys = .ok st3) (cid : ChangeId) (ag it : String) (b : Base)
    (files : List (List String × Bytes)) :
    priorLandingW st3 (preHint2 st st3 cid) ag it b files = priorLanding st3 ag it b files := by
  unfold priorLanding priorLandingW
  simp only [p4LandedOn_hint2 hl he]

/-- The hint is the replay, or the state before the landing, which the replay is
with its objects. -/
theorem preHint_cases {o l : Bytes} {st st2 : FState} (hl : FState.load o l = .ok st)
    {xs ys : List Bytes} (he : st.extend xs ys = .ok st2) (cid i : ChangeId) :
    preHint st st2 cid i = preSt st2 i ∨
      (preHint st st2 cid i = some st ∧ preSt st2 i = some { st with objs := st2.objs }) := by
  unfold preHint
  split
  · next x y hd =>
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨rfl, hn⟩, hy, hx⟩ := hc
      exact .inr ⟨rfl, preSt_hint hl he hn hd hy hx⟩
    · exact .inl rfl
  · exact .inl (by simp)

/-- The theorems P4 restored, for a retry's reply, from the hint: the same. -/
theorem p4Dropped_hint {o l : Bytes} {st st2 : FState} (hl : FState.load o l = .ok st)
    {xs ys : List Bytes} (he : st.extend xs ys = .ok st2) (cid : ChangeId)
    (files : List (List String × Bytes)) (b : Base) (c : ChangeId) :
    p4Dropped st2 (preHint st st2 cid) files b c = p4Dropped st2 (preSt st2) files b c := by
  unfold p4Dropped
  rcases preHint_cases hl he cid c with h | ⟨h1, h2⟩
  · rw [h]
  · rw [h1, h2]; rfl

end Mochi.Impl.Agent
