import Mochi.Hot.FlagsExt
import Mochi.Hot.PlanT
import Mochi.Hot.StoreOrd
import Mochi.Impl.CliIO
import Mochi.Impl.Agent.LinearHead

/-!
# C27-P2: the kept flags table after a landing

`resolve` reports which of the named items are still open after its own landing,
on the state the landing made. The daemon keeps the flags table of its snapshot
(`TabOK st rows`); the table of the state after one landing is that table
extended by the landing (`extendRows`), because a landing only appends to the
store and to `main`, and the flags of the landings already on `main` do not change
as the store grows (`flagTab_append`). Here that is proved for the store the
landing's records make (`tabOK_landStore`), on a store built by `mochi` commands.

* `built_depsIn`: in a built store, every stored change's dependencies are stored.
* `run_grows`: a run of the store only appends to the store and to `main`.
* `landStore_grows`: the store files after a landing load to a state whose store
  and `main` extend those before it.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli BuiltInv BuiltMain

/-! ## Built stores -/

theorem built_depsIn {cs : Cli.State} (h : Built cs) :
    ∀ c ∈ cs.store.repo.store, ∀ d ∈ c.deps, ∃ c' ∈ cs.store.repo.store, c'.id = d := by
  induction h with
  | empty => intro c hc; simp [Cli.State.empty, EStore.init] at hc
  | @snapshot st st' W on ag it rd ms acts hb _ hs ih =>
    obtain ⟨c, hcd, hS⟩ := doSnapshotFolded_store hs
    have hinv := (built_inv hb).1
    rw [hS]
    intro x hx d hd
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨c', hc', hid⟩ := ih x hx d hd
      exact ⟨c', List.mem_append_left _ hc', hid⟩
    · rw [List.mem_singleton] at hx
      subst hx
      obtain ⟨c', hc', hid⟩ := hinv.mainIn d (hcd d hd)
      exact ⟨c', List.mem_append_left _ hc', hid⟩
  | @merge st c s' hb hl ih =>
    show ∀ x ∈ s'.repo.store, _
    rw [land_store hl]
    exact ih
  | @mergeHeads st st' ag it acts hb hm ih =>
    obtain ⟨hh, objs, s1, -, hs1, hl1, -, -⟩ := doMergeHeads_eq hm
    have hinv := (built_inv hb).1
    rw [land_store hl1, submit_store hs1]
    intro x hx d hd
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨c', hc', hid⟩ := ih x hx d hd
      exact ⟨c', List.mem_append_left _ hc', hid⟩
    · rw [List.mem_singleton] at hx
      subst hx
      obtain ⟨c', hc', hid⟩ := hinv.mainIn d (frontier_sub st d hd)
      exact ⟨c', List.mem_append_left _ hc', hid⟩
  | @chmods st st' ag it ops acts hb hm ih =>
    -- a mode change's deps are the frontier, as a merge-heads' (C27-R-modes-land)
    obtain ⟨hh, objs, s1, -, hs1, hl1, -, -⟩ := doChmods_eq hm
    have hinv := (built_inv hb).1
    rw [land_store hl1, submit_store hs1]
    intro x hx d hd
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨c', hc', hid⟩ := ih x hx d hd
      exact ⟨c', List.mem_append_left _ hc', hid⟩
    · rw [List.mem_singleton] at hx
      subst hx
      obtain ⟨c', hc', hid⟩ := hinv.mainIn d (frontier_sub st d hd)
      exact ⟨c', List.mem_append_left _ hc', hid⟩

/-! ## Runs only append -/

theorem step_grows {a b : EStore} (h : EStore.Step a b) :
    (∃ T, b.repo.store = a.repo.store ++ T) ∧ ∃ X, b.repo.main = a.repo.main ++ X := by
  cases h with
  | submit c hs => exact ⟨⟨[c], submit_store hs⟩, ⟨[], by
      unfold EStore.submit at hs; split at hs
      · cases hs
      · cases hs; simp⟩⟩
  | land i hl =>
    obtain ⟨c, -, -, rfl⟩ := land_id hl
    exact ⟨⟨[], by simp [EStore.landC]⟩, ⟨[c.id], rfl⟩⟩

theorem run_grows {a b : EStore} (h : EStore.Run a b) :
    (∃ T, b.repo.store = a.repo.store ++ T) ∧ ∃ X, b.repo.main = a.repo.main ++ X := by
  induction h with
  | refl => exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
  | step hs _ ih =>
    obtain ⟨⟨T1, h1⟩, ⟨X1, g1⟩⟩ := step_grows hs
    obtain ⟨⟨T2, h2⟩, ⟨X2, g2⟩⟩ := ih
    exact ⟨⟨T1 ++ T2, by rw [h2, h1, List.append_assoc]⟩, ⟨X1 ++ X2, by rw [g2, g1, List.append_assoc]⟩⟩

/-! ## The reference store after a landing's commands -/

theorem quiet_err (d : Disk) (m : String) : d.performAll [.err m] = d := by
  apply performAll_quiet; intro a ha; simp at ha; subst ha; rfl

/-- After a `snapshot`, the reference store loads, by a run of the store. -/
theorem ref_snapshot {rd : Disk} {cs : Cli.State} (hl : Cli.load rd.objs rd.log = .ok cs) (dir : String)
    (on : Option ChangeId) (ag it : String) (rr : List (List String)) (files : List (List String × Bytes)) :
    ∃ cs', (rd.performAll (Cli.run (.snapshot dir on ag it rr) rd.objs rd.log files)).load = .ok cs' ∧
      EStore.Run cs.store cs'.store := by
  simp only [Cli.run, hl]
  split
  · rw [quiet_err]; exact ⟨cs, hl, .refl _⟩
  · split
    · next st' acts hs => exact ⟨st', load_snapshot hl hs, doSnapshot_run hs⟩
    · rw [quiet_err]; exact ⟨cs, hl, .refl _⟩

/-- After a `merge`, likewise. -/
theorem ref_merge {rd : Disk} {cs : Cli.State} (hl : Cli.load rd.objs rd.log = .ok cs) (c : ChangeId) :
    ∃ cs', (rd.performAll (Cli.run (.merge c) rd.objs rd.log [])).load = .ok cs' ∧
      EStore.Run cs.store cs'.store := by
  cases hc : cs.store.land c with
  | some s' => exact ⟨_, load_merge hl hc, .step (.land c hc) (.refl _)⟩
  | none =>
    have : Cli.run (.merge c) rd.objs rd.log [] = [.err s!"cannot land change {c}\n"] := by
      simp only [Cli.run, hl, hc]
    rw [this, quiet_err]; exact ⟨cs, hl, .refl _⟩

/-! ## A landing's store files, against the reference -/

/-- One command on the reference disk, as `Twin.cmd` runs it. -/
def refCmd (rd : Disk) (c : Cmd) (fs : List (List String × Bytes)) : Disk :=
  rd.performAll (Cli.run c rd.objs rd.log fs)

theorem twin_cmd' (hF : NoCollisionF) (hR : NoCollisionR) {fd rd : Disk} (h : Twin fd rd) (c : Cmd)
    (fs : List (List String × Bytes)) :
    Twin (fd.performAll (Fast.run c fd.objs fd.log fs)) (refCmd rd c fs) :=
  Twin.cmd c fs h (hF _ _ _) (hR _ _ _)

/-- **A landing only appends** to the store and to `main`: the state its store
files load to extends the state before it, and they are a twin of a reference
disk (so built by `mochi` commands). -/
theorem landStore_grows (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {rd0 : Disk}
    (htw : Twin ⟨o, l⟩ rd0) {st : FState} (h : FState.load o l = .ok st)
    (files : List (List String × Bytes)) (dir ag it : String) (rr : List (List String))
    (on : Option ChangeId) (cid : ChangeId) {st2 : FState}
    (h2 : FState.load ((⟨o, l⟩ : Disk).performAll (landStore o l files dir ag it rr on cid)).objs
      ((⟨o, l⟩ : Disk).performAll (landStore o l files dir ag it rr on cid)).log = .ok st2) :
    (∃ rd2, Twin ((⟨o, l⟩ : Disk).performAll (landStore o l files dir ag it rr on cid)) rd2) ∧
      (∃ T, storeOf st2 = storeOf st ++ T) ∧ ∃ X, mainOf st2 = mainOf st ++ X := by
  obtain ⟨cs, hl, -, -, -, hS, hM⟩ := storeOf_twin htw h
  have t1 := twin_cmd' hF hR htw (.snapshot dir on ag it rr) files
  obtain ⟨cs1, hl1, hr1⟩ := ref_snapshot hl dir on ag it rr files
  -- the reference disk after the landing, the state it loads to, and the run to it
  have key : ∃ rd2, Twin ((⟨o, l⟩ : Disk).performAll (landStore o l files dir ag it rr on cid)) rd2 ∧
      ∃ cs2, Cli.load rd2.objs rd2.log = .ok cs2 ∧ EStore.Run cs.store cs2.store := by
    rcases landStore_store o l files dir ag it rr on cid with e | e
    · rw [e]; exact ⟨_, t1, cs1, hl1, hr1⟩
    · rw [e]
      obtain ⟨cs2, hl2, hr2⟩ := ref_merge hl1 cid
      exact ⟨_, twin_cmd' hF hR t1 (.merge cid) [], cs2, hl2, run_trans hr1 hr2⟩
  obtain ⟨rd2, t2, cs2, hl2, hr⟩ := key
  refine ⟨⟨rd2, t2⟩, ?_⟩
  obtain ⟨cs2', hl2', -, -, -, hS2, hM2⟩ := storeOf_twin t2 h2
  rw [hl2] at hl2'
  cases hl2'
  obtain ⟨⟨T, hT⟩, ⟨X, hX⟩⟩ := run_grows hr
  exact ⟨⟨T, by rw [hS2, hS, hT]⟩, ⟨X, by rw [hM2, hM, hX]⟩⟩

/-! ## The table after a landing -/

/-- **The kept table, extended by the landing, is the table of the state the
landing makes**, on a store built by `mochi` commands. -/
theorem tabOK_landStore (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {rd0 : Disk}
    (htw : Twin ⟨o, l⟩ rd0) {st : FState} (h : FState.load o l = .ok st)
    (files : List (List String × Bytes)) (dir ag it : String) (rr : List (List String))
    (on : Option ChangeId) (cid : ChangeId) {st2 : FState}
    (h2 : FState.load ((⟨o, l⟩ : Disk).performAll (landStore o l files dir ag it rr on cid)).objs
      ((⟨o, l⟩ : Disk).performAll (landStore o l files dir ag it rr on cid)).log = .ok st2)
    {rows : List (ChangeId × List Flag)} (hT : TabOK st rows) :
    TabOK st2 (extendRows st2 (mainOf st).length rows) := by
  obtain ⟨⟨rd2, t2⟩, ⟨T, hT2⟩, ⟨X, hX⟩⟩ := landStore_grows hF hR htw h files dir ag it rr on cid h2
  obtain ⟨cs, -, hb, -, -, hS, hM⟩ := storeOf_twin htw h
  obtain ⟨cs2, -, hb2, -, -, hS2, -⟩ := storeOf_twin t2 h2
  obtain ⟨hinv, hord⟩ := built_inv hb
  have hids : ((storeOf st ++ T).map (·.id)).Nodup := by
    rw [← hT2, hS2]; exact (built_inv hb2).1.ids
  have hcl : ∀ c ∈ storeOf st, ∀ d ∈ c.deps, ∃ c' ∈ storeOf st, c'.id = d := by
    rw [hS]; exact built_depsIn hb
  have hMn : (mainOf st).Nodup := by rw [hM]; exact hinv.main
  have hin : ∀ x ∈ mainOf st, ∃ c ∈ storeOf st, c.id = x := by
    rw [hS, hM]; exact hinv.mainIn
  have hord' : ∀ j (hj : j < (mainOf st).length), ∀ c ∈ storeOf st, c.id = (mainOf st)[j] →
      ∀ d ∈ c.deps, d ∈ (mainOf st).take j := by
    intro j hj c hc hcj d hd
    have hj' : j < cs.store.repo.main.length := by rw [← hM]; exact hj
    have hc' : c ∈ cs.store.repo.store := by rw [← hS]; exact hc
    have hcj' : cs.store.repo.main[j] = c.id := by
      rw [hcj]; simp only [hM]
    have := hord c hc' j hj' hcj' d hd
    rw [hM]; exact this
  refine ⟨replay_twin t2 h2, ?_⟩
  have hm : (mainOf st).length ≤ (mainOf st2).length := by rw [hX]; simp
  apply extendRows_eq t2 h2 hm
  rw [hT2, hX, List.take_left' rfl, flagTab_append hids hcl hMn hin hord']
  exact hT.2

end Mochi.Impl.Agent
