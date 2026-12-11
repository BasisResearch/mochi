import Mochi.Hot.Grow
import Mochi.Hot.KeyEnv
import Mochi.Impl.Fast.Proof.StoreStable

/-!
# C27-S4: a landed change's view keeps its lines as the store grows (the frame)

`flatOf st c f`: the line ids of file `f` in change `c`'s view. A landed
change's snapshot is never rewritten by later records (`replays_snaps`), and
its line graph's ops keep their entries and ancestors in any later state of
the store (`agree_grow`), so `flatOf_extend`: extending the state by any
batch leaves `flatOf` of every change on main unchanged, given the invariant
before and after (as the daemon has it for every snapshot: Twin).
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.TreeK

/-- The line ids of file `f` in change `c`'s view. -/
def flatOf (st : FState) (c : ChangeId) (f : Nat) : Option (List Nat) :=
  FL.flatten st.env (st.snapAt c (fileKey f)).asLines

/-! ## Snapshots of main are never rewritten -/

def MainIn (s : FState) : Prop := ∀ c ∈ s.main.toList, s.mainSet.contains c = true

theorem replay_snaps {s s' : FState} {r : Record Cli.Hash} (h : FState.replay s r = .ok s')
    (hM : MainIn s) : MainIn s' ∧ (∀ c ∈ s.main.toList, c ∈ s'.main.toList) ∧
      ∀ c ∈ s.main.toList, s'.snaps.getD c {} = s.snaps.getD c {} := by
  cases r with
  | submit hh =>
    unfold FState.replay at h
    cases hg : FObjs.getObj cobjC s.objs hh with
    | none => simp [hg] at h
    | some o =>
      simp only [hg] at h
      cases hs : FState.submit o s with
      | none => simp [hs] at h
      | some s1 =>
        simp only [hs] at h; cases h
        have F := submit_facts hs
        refine ⟨?_, ?_, ?_⟩
        · intro c hc; simp only [F.main, F.mainSet] at hc ⊢; exact hM c hc
        · intro c hc; simp only [F.main]; exact hc
        · intro c _; simp only [F.snaps]
  | land i =>
    simp only [FState.replay] at h
    cases hl : FState.land i s with
    | none => simp [hl] at h
    | some s1 =>
      simp only [hl] at h; cases h
      obtain ⟨o, -, hi, -, rfl⟩ := FState.land_facts hl
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
        simp only [Std.HashSet.contains_insert]
        rcases hc with hc | rfl
        · simp [hM c hc]
        · simp
      · intro c hc; simp only [Array.toList_push, List.mem_append]; exact .inl hc
      · intro c hc
        have hne : i ≠ c := by
          intro e; subst e; rw [hM _ hc] at hi; cases hi
        simp only [Std.HashMap.getD_insert, beq_iff_eq, hne, ↓reduceIte]

theorem replays_snaps : ∀ (rs : List (Record Cli.Hash)) {s s' : FState},
    rs.foldlM FState.replay s = .ok s' → MainIn s →
      ∀ c ∈ s.main.toList, s'.snaps.getD c {} = s.snaps.getD c {}
  | [], s, s', h, _ => by cases h; intros; rfl
  | r :: rs, s, s', h, hM => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i s1 h1
      obtain ⟨hM1, hm1, hs1⟩ := replay_snaps h1 hM
      intro c hc
      rw [replays_snaps rs h hM1 c (hm1 c hc), hs1 c hc]

/-! ## The line graph's ops agree -/

theorem agree_grow {st st2 : FState} (I : st.Inv) (I2 : st2.Inv) (g : Grow st st2) {k : String}
    {ks : List String} (X : FRC) (hX : st.RegF (k :: ks) X) :
    KeyEnv.Agree (· ∈ X.asLines.ops) st.env st2.env := by
  -- every op of the graph is some change's line op, registered alike in both states
  have reg : ∀ i ∈ X.asLines.ops, ∃ co, st.env.ops[i]? = some co ∧ st2.env.ops[i]? = some co ∧
      st.changes.contains co.chg = true := by
    intro i hi
    obtain ⟨c, o, hc, hx⟩ := hX i hi
    rw [I.lineIds c o hc] at hx
    obtain ⟨e, he, hei⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    subst hei
    refine ⟨_, I.opsReg c o hc k ks j hj, I2.opsReg c o (g.chg c o hc) k ks j hj, ?_⟩
    exact contains_iff_get.2 ⟨o, hc⟩
  refine ⟨fun i hi => ?_, fun i o hi ho => ?_, fun i j a b hi hj ha hb => ?_⟩
  · obtain ⟨co, h1, h2, -⟩ := reg i hi; rw [h1, h2]
  · rw [I.envWF i o ho]; exact hi
  · obtain ⟨cb, h1, -, hcb⟩ := reg j hj
    rw [h1] at hb; cases hb
    unfold Env.hb
    rw [g.anc _ hcb]

/-- **The frame**: a change on main renders to the same line ids in any extension of the state. -/
theorem flatOf_extend {st st2 : FState} (I : st.Inv) (I2 : st2.Inv) {xs ys : List Bytes}
    (he : st.extend xs ys = .ok st2) {c : ChangeId} (hc : c ∈ st.main.toList) (f : Nat) :
    flatOf st2 c f = flatOf st c f := by
  unfold FState.extend at he
  cases hos : xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) st.objs with
  | none => simp [hos] at he
  | some os =>
    simp only [hos] at he
    cases hrs : ys.mapM (Record.codec Codec.bytes).decode with
    | none => simp [hrs] at he
    | some rs =>
      simp only [hrs] at he
      have g0 := grow_replays rs he
      have g : Grow st st2 := ⟨g0.ord, g0.main, g0.chg, g0.anc, g0.tids, g0.lops⟩
      have hM : MainIn { st with objs := os } := fun c hc => (I.mainSet c).2 hc
      have hsn := replays_snaps rs he hM c hc
      have hsnap : ∀ p, st2.snapAt c p = st.snapAt c p := by
        intro p; unfold FState.snapAt; rw [hsn]
      unfold flatOf
      rw [hsnap]
      have hreg := (I.snap_fok c (fileKey f)).2
      have A := agree_grow I I2 g (k := "f") (ks := [toString f]) _ hreg
      have hcan : FL.Canon st.env (st.snapAt c (fileKey f)).asLines := (I.snapOK c (fileKey f)).1
      have hap := KeyEnv.apply_agree A (st.snapAt c (fileKey f)).asLines.ops (fun i hi => hi)
        (KeyEnv.empty_inv _)
      have hinv : KeyEnv.Inv (· ∈ (st.snapAt c (fileKey f)).asLines.ops) (st.snapAt c (fileKey f)).asLines := by
        have e := hap.2
        rw [← hcan] at e
        exact e
      exact (KeyEnv.flatten_agree A hinv).symm

end Mochi.Impl.Fast
