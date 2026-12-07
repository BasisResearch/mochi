import Mochi.Swap.Wal

/-!
# Liveness of the swap protocol without faults

`recover_live`: from any state whose parent has finitely many entries, the boot
reaches `serve` reporting one recovery, on either platform. `serve_live`: a
served batch is acknowledged. Each uses only successful calls, plus `enoent`,
`eexist` and `enotempty` where the protocol ignores the result.
-/

namespace Mochi.Swap

open Mochi.Crash (Bytes Ino Name FOp applyOps applyDOps File Dir DOp Batch Obs valid objF logF dirtyF)
open Mochi.Impl (frames readFrames Codec)

variable {p : Plat}

theorem exec_trans {P : Prog Batch Obs} {a b c : P.Ctl × FS} {os os' : List Obs}
    (h₁ : Exec p P a os b) (h₂ : Exec p P b os' c) : Exec p P a (os ++ os') c := by
  induction h₁ with
  | refl => exact h₂
  | call hn hs _ ih => exact .call hn hs (ih h₂)
  | recv hn _ ih => exact .recv hn (ih h₂)
  | emit hn _ ih => exact .emit hn (ih h₂)
  | crash hc _ ih => exact .crash hc (ih h₂)

theorem writeRet_full (d : Bytes) : writeRet d d.length = .wrote d.length := by simp [writeRet]

/-! ## Names -/

theorem le_foldr_max {ks : List Nat} {k g : Nat} (h : k ∈ ks) : k ≤ ks.foldr max g := by
  induction ks with
  | nil => simp at h
  | cons a ks ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem stg_lt_fresh {l : List DName} {k g : Nat} (h : DName.stg k ∈ l) : k < fresh l g := by
  have : k ∈ stgIdx l := List.mem_filterMap.2 ⟨_, h, rfl⟩
  have := le_foldr_max (g := g) (List.mem_append_left (oldIdx l) this)
  unfold fresh; omega

theorem old_lt_fresh {l : List DName} {k g : Nat} (h : DName.old k ∈ l) : k < fresh l g := by
  have : k ∈ oldIdx l := List.mem_filterMap.2 ⟨_, h, rfl⟩
  have := le_foldr_max (g := g) (List.mem_append_right (stgIdx l) this)
  unfold fresh; omega

theorem top?_mem {ks : List Nat} {j : Nat} (h : top? ks = some j) : j ∈ ks := by
  induction ks generalizing j with
  | nil => simp [top?] at h
  | cons a ks ih =>
    simp only [top?, List.foldr_cons, Option.some.injEq] at h
    cases hm : ks.foldr (fun a m => some (max a (m.getD a))) none with
    | none => rw [hm] at h; simp at h; subst h; exact List.mem_cons_self
    | some m =>
      rw [hm] at h; simp only [Option.getD_some] at h
      have hm' : m ∈ ks := ih hm
      rcases Nat.le_total a m with hle | hle
      · rw [Nat.max_eq_right hle] at h; subst h; exact List.mem_cons_of_mem _ hm'
      · rw [Nat.max_eq_left hle] at h; subst h; exact List.mem_cons_self

/-! ## Single steps -/

theorem ents_some {fs : FS} {d : DName} {f : Name} {i : Ino} (h : fs.ents d f = some i) :
    ∃ x, fs.pcache d = some x ∧ (fs.dirs x).cache f = some i := by
  cases hd : fs.pcache d with
  | none => simp [FS.ents, hd] at h
  | some x => exact ⟨x, rfl, by simpa [FS.ents, hd] using h⟩

/-- A read: data or `enoent`, changing nothing. -/
theorem read_any (fs : FS) (d : DName) (f : Name) :
    (∃ b, Step p fs (.read d f) (.data b) fs) ∨ Step p fs (.read d f) .enoent fs := by
  cases h : fs.ents d f with
  | none => exact Or.inr (.enoent rfl h)
  | some i => obtain ⟨x, hx, hi⟩ := ents_some h; exact Or.inl ⟨_, .read hx hi⟩

/-- An unlink whose result is ignored. -/
theorem unlink_any (fs : FS) (d : DName) (f : Name) : ∃ r fs', Step p fs (.unlink d f) r fs' := by
  cases h : fs.ents d f with
  | none => exact ⟨_, _, .enoent rfl h⟩
  | some i => obtain ⟨x, hx, hi⟩ := ents_some h; exact ⟨_, _, .unlink hx hi⟩

theorem rmdir_any (fs : FS) (d : DName) : ∃ r fs', Step p fs (.rmdir d) r fs' := by
  cases h : fs.pcache d with
  | none => exact ⟨_, _, .rmdirMissing h⟩
  | some x =>
    by_cases he : ∀ f, (fs.dirs x).cache f = none
    · exact ⟨_, _, .rmdir h he⟩
    · obtain ⟨f, hf⟩ := Classical.not_forall.1 he
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hf
      exact ⟨_, _, .rmdirFull h hi⟩

/-! ## The slow path -/

theorem clean_live (co cl : Bytes) :
    ∀ (todo : List DName) (fls : List Name) (fs : FS),
      ∃ fs', Exec p wal (cleanNext todo fls co cl, fs) [] (Ctl.recovered co cl, fs') := by
  intro todo
  induction todo with
  | nil => intro _ fs; exact ⟨fs, .refl⟩
  | cons d todo ih =>
    intro fls
    induction fls with
    | nil =>
      intro fs
      obtain ⟨r, fs₁, hs⟩ := rmdir_any (p := p) fs d
      obtain ⟨fs', e⟩ := ih leftFiles fs₁
      exact ⟨fs', .call rfl hs e⟩
    | cons f fls ihf =>
      intro fs
      obtain ⟨r, fs₁, hs⟩ := unlink_any (p := p) fs d f
      obtain ⟨fs', e⟩ := ihf fs₁
      exact ⟨fs', .call rfl hs e⟩

/-- Read the source's two files. -/
theorem readS_live (fs : FS) (src : DName) (l : List DName) (g : Nat) :
    ∃ co cl, Exec p wal (Ctl.readSO src l g, fs) [] (Ctl.mkS l g co cl, fs) := by
  have hL : ∀ co, ∃ cl, Exec p wal (Ctl.readSL src l g co, fs) [] (Ctl.mkS l g co cl, fs) := by
    intro co
    rcases read_any (p := p) fs src logF with ⟨b, h⟩ | h
    · exact ⟨b, .call rfl h .refl⟩
    · exact ⟨[], .call rfl h .refl⟩
  rcases read_any (p := p) fs src objF with ⟨b, h⟩ | h
  · obtain ⟨cl, e⟩ := hL b; exact ⟨b, cl, .call rfl h e⟩
  · obtain ⟨cl, e⟩ := hL []; exact ⟨[], cl, .call rfl h e⟩

/-- Find the source below staging index `k` and read it. -/
theorem findFrom_live (fs : FS) (l : List DName) :
    ∀ k, ∃ co cl, Exec p wal (findFrom l k, fs) [] (Ctl.mkS l 0 co cl, fs) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    unfold findFrom
    split
    · rename_i j hj
      have hjk : j < k := (List.mem_filter.1 (top?_mem hj)).2 |> of_decide_eq_true
      rcases read_any (p := p) fs (.stg j) doneF with ⟨b, h⟩ | h
      · obtain ⟨co, cl, e⟩ := readS_live (p := p) fs (.stg j) l 0
        exact ⟨co, cl, .call rfl h e⟩
      · obtain ⟨co, cl, e⟩ := ih j hjk
        exact ⟨co, cl, .call rfl h e⟩
    · split
      · exact readS_live fs _ l 0
      · exact ⟨[], [], .refl⟩

theorem create_step (fs : FS) {d : DName} {x : DId} {f : Name}
    (hx : fs.pcache d = some x) (hf : (fs.dirs x).cache f = none) :
    ∃ fs', Step p fs (.create d f) .ok fs' ∧ fs'.pcache = fs.pcache ∧
      ∀ g, (fs'.dirs x).cache g = if g = f then some fs.next else (fs.dirs x).cache g :=
  ⟨_, .create hx hf, rfl, fun g => by simp [FS.dop, FS.setDir, DOp.apply]⟩

theorem write_step (fs : FS) {d : DName} {x : DId} {f : Name} {i : Ino} (b : Bytes)
    (hx : fs.pcache d = some x) (hi : (fs.dirs x).cache f = some i) :
    ∃ fs', Step p fs (.write d f 0 b) (.wrote b.length) fs' ∧ fs'.pcache = fs.pcache ∧ fs'.dirs = fs.dirs :=
  by
    have h := Step.write (p := p) (off := 0) (b := b) hx hi (Nat.le_refl b.length)
    rw [writeRet_full] at h
    exact ⟨_, h, rfl, rfl⟩

theorem fsync_step (fs : FS) {d : DName} {x : DId} {f : Name} {i : Ino}
    (hx : fs.pcache d = some x) (hi : (fs.dirs x).cache f = some i) :
    ∃ fs', Step p fs (.fsync d f) .ok fs' ∧ fs'.pcache = fs.pcache ∧ fs'.dirs = fs.dirs :=
  ⟨_, Step.fsync hx hi, rfl, rfl⟩

theorem fsyncdir_step (fs : FS) {d : DName} {x : DId} (hx : fs.pcache d = some x) :
    ∃ fs', Step p fs (.fsyncdir d) .ok fs' ∧ fs'.pcache = fs.pcache :=
  ⟨_, Step.fsyncdir hx, rfl⟩

/-- A new directory gets four files, synced data, and is synced. -/
theorem stage_live (fs : FS) (l : List DName) (g : Nat) (co cl : Bytes) (x : DId)
    (hx : fs.pcache (.stg (fresh l g)) = some x) (hempty : ∀ f, (fs.dirs x).cache f = none) :
    ∃ fs', Exec p wal (Ctl.crD l g co cl, fs) []
      (if DName.store ∈ l then Ctl.mvM l g co cl else Ctl.mvS l g co cl, fs') ∧ fs'.pcache = fs.pcache := by
  obtain ⟨fs₁, s₁, p₁, c₁⟩ := create_step (p := p) (f := dirtyF) fs hx (hempty dirtyF)
  have hx₁ : fs₁.pcache (.stg (fresh l g)) = some x := p₁ ▸ hx
  obtain ⟨fs₂, s₂, p₂, c₂⟩ := create_step (p := p) (f := objF) fs₁ hx₁ (by rw [c₁]; simp [hempty, objF, dirtyF])
  have hx₂ : fs₂.pcache (.stg (fresh l g)) = some x := p₂ ▸ hx₁
  obtain ⟨fs₃, s₃, p₃, c₃⟩ := create_step (p := p) (f := logF) fs₂ hx₂ (by rw [c₂, c₁]; simp [hempty, objF, logF, dirtyF])
  have hx₃ : fs₃.pcache (.stg (fresh l g)) = some x := p₃ ▸ hx₂
  have ho : (fs₃.dirs x).cache objF = some fs₁.next := by rw [c₃, c₂]; simp [objF, logF]
  have hl : (fs₃.dirs x).cache logF = some fs₂.next := by rw [c₃]; simp [logF]
  have hd : (fs₃.dirs x).cache doneF = none := by rw [c₃, c₂, c₁]; simp [hempty, objF, logF, dirtyF, doneF]
  obtain ⟨fs₄, s₄, p₄, d₄⟩ := write_step (p := p) fs₃ (valid co) hx₃ ho
  obtain ⟨fs₅, s₅, p₅, d₅⟩ := fsync_step (p := p) fs₄ (p₄ ▸ hx₃) (d₄ ▸ ho)
  obtain ⟨fs₆, s₆, p₆, d₆⟩ := write_step (p := p) fs₅ (valid cl) (p₅ ▸ p₄ ▸ hx₃) (d₅ ▸ d₄ ▸ hl)
  obtain ⟨fs₇, s₇, p₇, d₇⟩ := fsync_step (p := p) fs₆ (p₆ ▸ p₅ ▸ p₄ ▸ hx₃) (d₆ ▸ d₅ ▸ d₄ ▸ hl)
  have hx₇ : fs₇.pcache (.stg (fresh l g)) = some x := by rw [p₇, p₆, p₅, p₄]; exact hx₃
  obtain ⟨fs₈, s₈, p₈, c₈⟩ := create_step (p := p) (f := doneF) fs₇ hx₇ (by rw [d₇, d₆, d₅, d₄]; exact hd)
  obtain ⟨fs₉, s₉, p₉, -⟩ := write_step (p := p) (f := doneF) (i := fs₇.next) fs₈ (Codec.encNat (fresh l g)) (p₈ ▸ hx₇)
    (by rw [c₈]; simp)
  obtain ⟨fs₁₀, s₁₀, p₁₀⟩ := fsyncdir_step (p := p) fs₉ (p₉ ▸ p₈ ▸ hx₇)
  refine ⟨fs₁₀, .call rfl s₁ (.call rfl s₂ (.call rfl s₃ (.call rfl s₄ (.call rfl s₅ (.call rfl s₆
    (.call rfl s₇ (.call rfl s₈ (.call rfl s₉ (.call rfl s₁₀ .refl))))))))), ?_⟩
  rw [p₁₀, p₉, p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁]

theorem pcache_mv {pc : PDir} {a b : DName} {x : DId} (ha : pc a = some x) (n : DName) :
    (POp.mv a b).apply pc n = if n = b then some x else if n = a then none else pc n := by
  simp [POp.apply, ha]

/-- From `mkS` to `recovered`, without faults. -/
theorem mkS_live (fs : FS) (l : List DName) (g : Nat) (co cl : Bytes)
    (hl : ∀ n, n ∈ l ↔ (fs.pcache n).isSome) :
    ∃ fs', Exec p wal (Ctl.mkS l g co cl, fs) [] (Ctl.recovered co cl, fs') := by
  have hS : fs.pcache (.stg (fresh l g)) = none := by
    cases h : fs.pcache (.stg (fresh l g)) with
    | none => rfl
    | some _ => exact absurd (stg_lt_fresh ((hl (.stg (fresh l g))).2 (by simp [h]))) (Nat.lt_irrefl _)
  have hO : fs.pcache (.old (fresh l g)) = none := by
    cases h : fs.pcache (.old (fresh l g)) with
    | none => rfl
    | some _ => exact absurd (old_lt_fresh ((hl (.old (fresh l g))).2 (by simp [h]))) (Nat.lt_irrefl _)
  obtain ⟨fs₁, s₁, hpc₁, hx₁, he₁⟩ : ∃ fs₁, Step p fs (.mkdir (.stg (fresh l g))) .ok fs₁ ∧
      (∀ m, m ≠ .stg (fresh l g) → fs₁.pcache m = fs.pcache m) ∧
      fs₁.pcache (.stg (fresh l g)) = some fs.dnext ∧ ∀ f, (fs₁.dirs fs.dnext).cache f = none :=
    ⟨_, .mkdir hS, fun m hm => by simp [FS.pop, POp.apply, hm], by simp [FS.pop, POp.apply],
      fun f => by simp [SDir.empty]⟩
  obtain ⟨fs₂, e₂, hpc₂⟩ := stage_live (p := p) fs₁ l g co cl fs.dnext hx₁ he₁
  have e₁ : Exec p wal (Ctl.mkS l g co cl, fs) [] (Ctl.crD l g co cl, fs₁) := .call rfl s₁ .refl
  -- the swap: `mvM` (if `.mochi` exists), `mvS`, `fsyncparent`
  have swap : ∀ g' : FS, g'.pcache (.stg (fresh l g)) = some fs.dnext → g'.pcache .store = none →
      ∃ fs', Exec p wal (Ctl.mvS l g co cl, g') [] (Ctl.recovered co cl, fs') := by
    intro g' hgx hgs
    obtain ⟨r₂, g₄, s₄⟩ := unlink_any (p := p)
      { g'.pop (.mv (.stg (fresh l g)) .store) with
        pdur := applyPOps (g'.pop (.mv (.stg (fresh l g)) .store)).ppend (g'.pop (.mv (.stg (fresh l g)) .store)).pdur,
        ppend := [] } .store dirtyF
    obtain ⟨g₅, e₅⟩ := clean_live (p := p) co cl (leftovers l g) leftFiles g₄
    exact ⟨g₅, .call rfl (Step.renamedir hgx hgs) (.call rfl Step.fsyncparent (.call rfl s₄ e₅))⟩
  by_cases hm : DName.store ∈ l
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((hl _).1 hm)
    have hy₂ : fs₂.pcache .store = some y := by rw [hpc₂, hpc₁ _ (by simp)]; exact hy
    have hO₂ : fs₂.pcache (.old (fresh l g)) = none := by rw [hpc₂, hpc₁ _ (by simp)]; exact hO
    have hg := pcache_mv (b := .old (fresh l g)) hy₂
    obtain ⟨fs', e⟩ := swap (fs₂.pop (.mv .store (.old (fresh l g))))
      (by show (POp.mv _ _).apply _ _ = _; rw [hg]; simp [hpc₂, hx₁])
      (by show (POp.mv _ _).apply _ _ = _; rw [hg]; simp)
    refine ⟨fs', exec_trans e₁ (exec_trans e₂ ?_)⟩
    simp only [hm]
    exact .call rfl (Step.renamedir hy₂ hO₂) e
  · have hs : fs.pcache .store = none := by
      cases h : fs.pcache .store with
      | none => rfl
      | some _ => exact absurd ((hl .store).2 (by simp [h])) hm
    obtain ⟨fs', e⟩ := swap fs₂ (by rw [hpc₂, hx₁]) (by rw [hpc₂, hpc₁ _ (by simp)]; exact hs)
    refine ⟨fs', exec_trans e₁ (exec_trans e₂ ?_)⟩
    simp only [hm]; exact e

theorem fastOK_data (co cl : Option Bytes) (b : Bytes) : fastOK co cl (.data b) = none := by
  cases co <;> cases cl <;> rfl

theorem boot_live (fs : FS) : ∃ co cl, Exec p wal (Ctl.bootO, fs) [] (Ctl.bootD co cl, fs) := by
  have hL : ∀ co : Option Bytes, ∃ cl, Exec p wal (Ctl.bootL co, fs) [] (Ctl.bootD co cl, fs) := by
    intro co
    rcases read_any (p := p) fs .store logF with ⟨b, h⟩ | h
    · exact ⟨_, .call rfl h .refl⟩
    · exact ⟨_, .call rfl h .refl⟩
  rcases read_any (p := p) fs .store objF with ⟨b, h⟩ | h
  · obtain ⟨cl, e⟩ := hL _; exact ⟨_, cl, .call rfl h e⟩
  · obtain ⟨cl, e⟩ := hL none; exact ⟨_, cl, .call rfl h e⟩

/-- From `list` to `serve`, without faults. -/
theorem slow_live (fs : FS) (hfin : ∃ l : List DName, ∀ n, n ∈ l ↔ (fs.pcache n).isSome) :
    ∃ objs recs lo ll fs', Exec p wal (Ctl.list, fs) [.recovered objs recs] (Ctl.serve lo ll, fs') := by
  obtain ⟨l, hl⟩ := hfin
  obtain ⟨g, co, cl, e₁⟩ : ∃ g co cl, Exec p wal (Ctl.list, fs) [] (Ctl.mkS l g co cl, fs) := by
    by_cases hm : DName.store ∈ l
    · rcases read_any (p := p) fs .store doneF with ⟨b, h⟩ | h
      · obtain ⟨co, cl, e⟩ := readS_live (p := p) fs .store l (genOf b)
        exact ⟨_, co, cl, .call rfl (Step.list hl) (by simp only [hm]; exact .call rfl h e)⟩
      · obtain ⟨co, cl, e⟩ := readS_live (p := p) fs .store l 0
        exact ⟨_, co, cl, .call rfl (Step.list hl) (by simp only [hm]; exact .call rfl h e)⟩
    · obtain ⟨co, cl, e⟩ := findFrom_live (p := p) fs l (fresh l 0)
      exact ⟨_, co, cl, .call rfl (Step.list hl) (by simp only [hm]; exact e)⟩
  obtain ⟨fs₂, e₂⟩ := mkS_live (p := p) fs l g co cl hl
  exact ⟨_, _, _, _, fs₂, exec_trans e₁ (exec_trans e₂ (.emit rfl .refl))⟩

/-- Without faults, recovery finishes from any state with a finite parent. -/
theorem recover_live' (fs : FS) (hfin : ∃ l : List DName, ∀ n, n ∈ l ↔ (fs.pcache n).isSome) :
    ∃ objs recs lo ll fs', Exec p wal (wal.boot, fs) [.recovered objs recs] (Ctl.serve lo ll, fs') := by
  obtain ⟨co, cl, e₁⟩ := boot_live (p := p) fs
  have slow : Exec p wal (Ctl.bootD co cl, fs) [] (Ctl.list, fs) →
      ∃ objs recs lo ll fs', Exec p wal (wal.boot, fs) [.recovered objs recs] (Ctl.serve lo ll, fs') := by
    intro e₂
    obtain ⟨_, _, _, _, _, e₃⟩ := slow_live (p := p) fs hfin
    exact ⟨_, _, _, _, _, exec_trans e₁ (exec_trans e₂ e₃)⟩
  rcases read_any (p := p) fs .store dirtyF with ⟨b, h⟩ | h
  · apply slow
    refine .call rfl h ?_
    show Exec p wal (match fastOK co cl (.data b) with | some (co, cl) => Ctl.fastRec co cl | none => Ctl.list, fs) _ _
    rw [fastOK_data]; exact .refl
  · cases hf : fastOK co cl .enoent with
    | none =>
      apply slow
      refine .call rfl h ?_
      show Exec p wal (match fastOK co cl .enoent with | some (co, cl) => Ctl.fastRec co cl | none => Ctl.list, fs) _ _
      rw [hf]; exact .refl
    | some q =>
      obtain ⟨a, b⟩ := q
      refine ⟨(readFrames a).1, (readFrames b).1, a.length, b.length, fs, exec_trans e₁ (.call rfl h ?_)⟩
      show Exec p wal (match fastOK co cl .enoent with | some (co, cl) => Ctl.fastRec co cl | none => Ctl.list, fs) _ _
      rw [hf]; exact .emit rfl .refl

/-- Without faults, a served batch is acknowledged. -/
theorem serve_live' (fs : FS) (lo ll : Nat) (b : Batch)
    (ho : fs.ents .store objF ≠ none) (hl : fs.ents .store logF ≠ none) :
    ∃ lo' ll' fs', Exec p wal (Ctl.serve lo ll, fs) [.begin b, .ack] (Ctl.serve lo' ll', fs') := by
  obtain ⟨io, hio⟩ := Option.ne_none_iff_exists'.1 ho
  obtain ⟨il, hil⟩ := Option.ne_none_iff_exists'.1 hl
  obtain ⟨x, hx, hxo⟩ := ents_some hio
  obtain ⟨x', hx', hxl⟩ := ents_some hil
  rw [hx] at hx'; cases hx'
  -- mark the store, keeping both files
  obtain ⟨fs₁, e₁, hx₁, ho₁, hl₁⟩ : ∃ fs₁, Exec p wal (Ctl.markB lo ll b, fs) [] (Ctl.appendO lo ll b, fs₁) ∧
      fs₁.pcache .store = some x ∧ (fs₁.dirs x).cache objF = some io ∧ (fs₁.dirs x).cache logF = some il := by
    cases h : (fs.dirs x).cache dirtyF with
    | none =>
      obtain ⟨fs₁, s₁, p₁, c₁⟩ := create_step (p := p) (f := dirtyF) fs hx h
      exact ⟨fs₁, .call rfl s₁ .refl, p₁ ▸ hx, by rw [c₁]; simpa [objF, dirtyF] using hxo,
        by rw [c₁]; simpa [logF, dirtyF] using hxl⟩
    | some i => exact ⟨fs, .call rfl (Step.eexist hx h) .refl, hx, hxo, hxl⟩
  have app : ∀ (g : FS) (f : Name) (i : Ino) (d : Bytes), g.pcache .store = some x → (g.dirs x).cache f = some i →
      ∃ g', Step p g (.append .store f d) (.wrote d.length) g' ∧ g'.pcache = g.pcache ∧ g'.dirs = g.dirs := by
    intro g f i d hg hi
    have h := Step.append (p := p) (b := d) hg hi (Nat.le_refl d.length)
    rw [writeRet_full] at h
    exact ⟨_, h, rfl, rfl⟩
  obtain ⟨g₁, t₁, q₁, r₁⟩ := app fs₁ objF io (frames b.objs) hx₁ ho₁
  obtain ⟨g₂, t₂, q₂, r₂⟩ := fsync_step (p := p) g₁ (q₁ ▸ hx₁) (r₁ ▸ ho₁)
  obtain ⟨g₃, t₃, q₃, r₃⟩ := app g₂ logF il (frames b.recs) (q₂ ▸ q₁ ▸ hx₁) (r₂ ▸ r₁ ▸ hl₁)
  obtain ⟨g₄, t₄, q₄, r₄⟩ := fsync_step (p := p) g₃ (q₃ ▸ q₂ ▸ q₁ ▸ hx₁) (r₃ ▸ r₂ ▸ r₁ ▸ hl₁)
  obtain ⟨r, g₅, t₅⟩ := unlink_any (p := p) g₄ .store dirtyF
  exact ⟨_, _, g₅, .recv (v := b) rfl (.emit rfl (exec_trans e₁
    (.call rfl t₁ (.call rfl t₂ (.call rfl t₃ (.call rfl t₄ (.emit rfl (.call rfl t₅ .refl))))))))⟩

end Mochi.Swap
