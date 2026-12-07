import Mochi.Swap.Proof.Ctl
import Mochi.Swap.Live

/-!
# The boot and the search for a source

Every step here is a read or the listing, so the file system is unchanged; what
changes is what the program knows. The search reads the cache, which is a view,
so what it finds is the source a boot from that view takes (`Cand`), and
`CrashOKP` says it is fine.
-/

namespace Mochi.Swap.Proof

open Mochi.Crash (Bytes Ino Name FOp applyOps Persist File Dir DOp applyDOps objF logF dirtyF valid Batch Obs)
open Mochi.Crash.Proof (GB OOK ROK PO PR readLog_nil)
open Mochi.Impl (readLog frames Codec)

variable {p : Plat} {P Q : List Bytes → Prop} {G : GB} {F : List Bytes × List Bytes} {fs fs' : FS}
  {x : Call} {k : Ret → Ctl} {r : Ret}

theorem kino_ents (fs : FS) (d : DName) (f : Name) : (kview fs).ino d f = fs.ents d f := by
  simp only [View.ino, kview, FS.ents]
  cases fs.pcache d <;> rfl

theorem cont_k (fs : FS) (d : DName) (f : Name) :
    cont (kview fs) d f = match fs.ents d f with | some i => (fs.files i).cache | none => [] := by
  simp only [cont, kino_ents]; rfl


theorem rep_cand {V : View} {d : DName} (h : Cand V (some d)) :
    Rep V (readLog (cont V d objF)) (readLog (cont V d logF)) := ⟨some d, h, rfl, rfl⟩

theorem rep_none {V : View} (h : Cand V none) : Rep V [] [] := ⟨none, h, by simp [srcC, readLog_nil], by simp [srcC, readLog_nil]⟩

theorem good_stop (h1 : CrashOKP P Q fs) (h2 : Bnd fs) (h3 : GenInv fs) (h4 : CleanInv fs) :
    Good P Q G F fs .stop := ⟨h1, h2, h3, h4, trivial⟩

/-- A step that leaves the file system alone. -/
theorem good_same {c : Ctl} (hg : Good P Q G F fs c) {c' : Ctl} (h : CtlInv P Q G F fs c') : Good P Q G F fs c' :=
  ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, h⟩

theorem fresh_gt (l : List DName) (g : Nat) : g < fresh l g := by
  have : g ≤ (stgIdx l ++ oldIdx l).foldr max g := by
    induction (stgIdx l ++ oldIdx l) with
    | nil => exact Nat.le_refl _
    | cons a t ih => exact Nat.le_trans ih (Nat.le_max_right _ _)
  unfold fresh; omega

theorem le_foldr_max' {ks : List Nat} {k g : Nat} (h : k ∈ ks) : k ≤ ks.foldr max g := by
  induction ks with
  | nil => simp at h
  | cons a ks ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem stg_lt {l : List DName} {k g : Nat} (h : DName.stg k ∈ l) : k < fresh l g := by
  have hk : k ∈ stgIdx l := List.mem_filterMap.2 ⟨_, h, rfl⟩
  have := le_foldr_max' (g := g) (List.mem_append_left (oldIdx l) hk)
  unfold fresh; omega

theorem old_lt {l : List DName} {k g : Nat} (h : DName.old k ∈ l) : k < fresh l g := by
  have hk : k ∈ oldIdx l := List.mem_filterMap.2 ⟨_, h, rfl⟩
  have := le_foldr_max' (g := g) (List.mem_append_right (stgIdx l) hk)
  unfold fresh; omega

/-- From `GenInv`: the fresh index is above every staging index any view names. -/
theorem viewsLt_of {fs : FS} {l : List DName} {g : Nat} (hgen : GenInv fs) (hl : Exact fs l)
    (hg : genC fs ≤ g) : ViewsLt fs (fresh l g) := by
  intro V hV k hk
  rcases hgen V hV k hk with h | ⟨j, hj, h | h⟩
  · exact Nat.lt_of_le_of_lt (Nat.le_trans h hg) (fresh_gt l g)
  · exact Nat.lt_of_le_of_lt hj (stg_lt ((hl _).2 (by simpa [Option.isSome_iff_ne_none] using h)))
  · exact Nat.lt_of_le_of_lt hj (old_lt ((hl _).2 (by simpa [Option.isSome_iff_ne_none] using h)))

/-! ## The boot's reads -/

theorem good_bootO (hg : Good P Q G F fs .bootO) (hn : walNext .bootO = .call x k) (hs : Step p fs x r fs') :
    Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨e, h⟩ := step_read hs
  rw [e]; refine good_same hg ?_
  rcases h with ⟨y, i, hy, hi, rfl⟩ | ⟨-, rfl⟩ | rfl
  · exact ⟨y, i, hy, hi, rfl⟩
  · trivial
  · trivial

theorem good_bootL {co : Option Bytes} (hg : Good P Q G F fs (.bootL co)) (hn : walNext (.bootL co) = .call x k)
    (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨e, h⟩ := step_read hs
  rw [e]
  have hco : ReadAs fs objF co := hg.2.2.2.2
  refine good_same hg ?_
  rcases h with ⟨y, i, hy, hi, rfl⟩ | ⟨-, rfl⟩ | rfl
  · exact ⟨hco, y, i, hy, hi, rfl⟩
  · exact ⟨hco, trivial⟩
  · exact ⟨hco, trivial⟩

theorem fastOK_some {co cl : Option Bytes} {r : Ret} {a b : Bytes} (h : fastOK co cl r = some (a, b)) :
    co = some a ∧ cl = some b ∧ r = .enoent ∧ valid a = a ∧ valid b = b := by
  match co, cl, r, h with
  | some co, some cl, .enoent, h =>
    simp only [fastOK] at h
    split at h
    · rename_i hv; cases h; exact ⟨rfl, rfl, rfl, hv.1, hv.2⟩
    · cases h

theorem good_bootD {co cl : Option Bytes} (hg : Good P Q G F fs (.bootD co cl))
    (hn : walNext (.bootD co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨e, h⟩ := step_read hs
  rw [e]
  obtain ⟨hok, hb, hgen, hcl, hco, hcl'⟩ := hg
  show Good P Q G F fs (match fastOK co cl r with | some (co, cl) => Ctl.fastRec co cl | none => Ctl.list)
  cases hf : fastOK co cl r with
  | none => exact ⟨hok, hb, hgen, hcl, trivial⟩
  | some ab =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨rfl, rfl, rfl, va, vb⟩ := fastOK_some hf
    obtain ⟨y, io, hy, hio, rfl⟩ := hco
    obtain ⟨y', il, hy', hil, rfl⟩ := hcl'
    rw [hy] at hy'; cases hy'
    have hd : (fs.dirs y).cache dirtyF = none := by
      rcases h with ⟨_, _, _, _, e⟩ | ⟨he, -⟩ | e
      · cases e
      · rwa [ents_eq hy] at he
      · cases e
    have hset := hcl y io il hy hd hio hil va vb
    refine ⟨hok, hb, hgen, hcl, ?_, ⟨y, io, il, hset, rfl, rfl⟩, va, vb⟩
    obtain ⟨e1, e2⟩ := rep_settled hset (isView_k fs) (rep_cand (.store (by simp [kview, hy])))
    have := hok _ (isView_k fs) _ _ (rep_cand (.store (by simp [kview, hy])))
    rw [e1, e2] at this; exact this

/-! ## Finding the source -/

theorem genC_some {fs : FS} {y : DId} {i : Ino} (hy : fs.pcache .store = some y)
    (hi : (fs.dirs y).cache doneF = some i) : genC fs = genOf (fs.files i).cache := by
  unfold genC; simp [View.ino, kview, hy, hi]

theorem genC_noDone {fs : FS} {y : DId} (hy : fs.pcache .store = some y)
    (hi : (fs.dirs y).cache doneF = none) : genC fs = 0 := by
  unfold genC; simp [View.ino, kview, hy, hi]

theorem genC_none {fs : FS} (hy : fs.pcache .store = none) : genC fs = 0 := by
  simp [genC, View.ino, kview, hy]

theorem top?_max {ks : List Nat} {j : Nat} (h : top? ks = some j) : ∀ a ∈ ks, a ≤ j := by
  induction ks generalizing j with
  | nil => intro a ha; simp at ha
  | cons b ks ih =>
    intro a ha
    simp only [top?, List.foldr_cons, Option.some.injEq] at h
    cases hm : ks.foldr (fun a m => some (max a (m.getD a))) none with
    | none =>
      rw [hm] at h; simp at h; subst h
      have hk : ks = [] := by
        cases ks with
        | nil => rfl
        | cons c t => simp [List.foldr_cons] at hm
      subst hk; simp at ha; omega
    | some m =>
      rw [hm] at h; simp only [Option.getD_some] at h
      have hle := ih hm
      rcases List.mem_cons.1 ha with rfl | ha
      · subst h; exact Nat.le_max_left _ _
      · subst h; exact Nat.le_trans (hle a ha) (Nat.le_max_right _ _)

theorem top?_none {ks : List Nat} (h : top? ks = none) : ks = [] := by
  cases ks with
  | nil => rfl
  | cons a t => simp [top?, List.foldr_cons] at h

theorem present_of_done {fs : FS} {l : List DName} (hl : Exact fs l) {d : DName}
    (h : hasDone (kview fs) d) : d ∈ l := by
  apply (hl d).2
  simp only [hasDone, View.ino, kview] at h
  cases e : fs.pcache d with
  | none => rw [e] at h; simp at h
  | some _ => simp

theorem good_findFrom {c : Ctl} {l : List DName} {k : Nat} (hg : Good P Q G F fs c) (hl : Exact fs l)
    (hm : DName.store ∉ l) (hk : ∀ j, k ≤ j → ¬ hasDone (kview fs) (.stg j)) (hv : ViewsLt fs (fresh l 0)) :
    Good P Q G F fs (findFrom l k) := by
  have hsn : (kview fs).pc .store = none := by
    show fs.pcache .store = none
    cases e : fs.pcache .store with
    | none => rfl
    | some _ => exact absurd ((hl _).2 (by simp [e])) hm
  have mem_stg : ∀ j, DName.stg j ∈ l → j ∈ stgIdx l := fun j h => List.mem_filterMap.2 ⟨_, h, rfl⟩
  have mem_old : ∀ j, DName.old j ∈ l → j ∈ oldIdx l := fun j h => List.mem_filterMap.2 ⟨_, h, rfl⟩
  unfold findFrom
  split
  · rename_i j hj
    have hjm := top?_mem hj
    have hjl : DName.stg j ∈ l := by
      obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 (List.mem_filter.1 hjm).1
      cases a <;> simp at e; subst e; exact ha
    refine good_same hg ⟨hl, hm, hjl, fun j' hj' hd => ?_, hv⟩
    by_cases hk' : k ≤ j'
    · exact hk j' hk' hd
    · have : j' ∈ (stgIdx l).filter (· < k) :=
        List.mem_filter.2 ⟨mem_stg _ (present_of_done hl hd), by simp; omega⟩
      have := top?_max hj j' this; omega
  · rename_i hnone
    have hns : ∀ j', ¬ hasDone (kview fs) (.stg j') := by
      intro j' hd
      by_cases hk' : k ≤ j'
      · exact hk j' hk' hd
      · have : j' ∈ (stgIdx l).filter (· < k) :=
          List.mem_filter.2 ⟨mem_stg _ (present_of_done hl hd), by simp; omega⟩
        rw [top?_none hnone] at this; simp at this
    split
    · rename_i j hj
      have hjl : DName.old j ∈ l := by
        obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 (top?_mem hj)
        cases a <;> simp at e; subst e; exact ha
      refine good_same hg ⟨.old hsn hns (Option.isSome_iff_ne_none.1 ((hl _).1 hjl)) (fun j' hj' => ?_), hv⟩
      exact top?_max hj j' (mem_old _ ((hl _).2 (by simpa [kview, Option.isSome_iff_ne_none] using hj')))
    · rename_i hno
      have hc : Cand (kview fs) none := .none hsn hns (fun j' => by
        cases e : fs.pcache (.old j') with
        | none => exact e
        | some _ =>
          have := mem_old _ ((hl _).2 (by rw [e]; rfl))
          rw [top?_none hno] at this; simp at this)
      have := hg.1 _ (isView_k fs) _ _ (rep_none hc)
      exact good_same hg ⟨by unfold ReadOK; rw [readLog_nil]; exact this, hv⟩

theorem good_list (hg : Good P Q G F fs .list) (hn : walNext .list = .call x k) (hs : Step p fs x r fs') :
    Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨e, h⟩ := step_list hs
  rw [e]
  rcases h with ⟨l, hl, rfl⟩ | rfl
  · show Good P Q G F fs (if DName.store ∈ l then .readGen l else findFrom l (fresh l 0))
    by_cases hm : DName.store ∈ l
    · simp only [hm, ↓reduceIte]; exact good_same hg ⟨hl, hm⟩
    · simp only [hm, ↓reduceIte]
      have hsn : fs.pcache .store = none := by
        cases e : fs.pcache .store with
        | none => rfl
        | some _ => exact absurd ((hl _).2 (by simp [e])) hm
      refine good_findFrom hg hl hm (fun j hj hd => ?_) (viewsLt_of hg.2.2.1 hl (by rw [genC_none hsn]; exact Nat.zero_le _))
      exact absurd (stg_lt (g := 0) (present_of_done hl hd)) (by omega)
  · exact good_same hg trivial

theorem good_readGen {l : List DName} (hg : Good P Q G F fs (.readGen l))
    (hn : walNext (.readGen l) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨e, h⟩ := step_read hs
  rw [e]
  obtain ⟨hl, hm⟩ : Exact fs l ∧ DName.store ∈ l := hg.2.2.2.2
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((hl _).1 hm)
  have hc : Cand (kview fs) (some .store) := .store (by simp [kview, hy])
  rcases h with ⟨y', i, hy', hi, rfl⟩ | ⟨he, rfl⟩ | rfl
  · rw [hy] at hy'; cases hy'
    exact good_same hg ⟨hc, viewsLt_of hg.2.2.1 hl (by rw [genC_some hy hi]; exact Nat.le_refl _)⟩
  · rw [ents_eq hy] at he
    exact good_same hg ⟨hc, viewsLt_of hg.2.2.1 hl (by rw [genC_noDone hy he]; exact Nat.le_refl _)⟩
  · exact good_same hg trivial

theorem good_findS {j : Nat} {l : List DName} (hg : Good P Q G F fs (.findS j l))
    (hn : walNext (.findS j l) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨e, h⟩ := step_read hs
  rw [e]
  obtain ⟨hl, hm, hj, hk, hv⟩ : Exact fs l ∧ DName.store ∉ l ∧ DName.stg j ∈ l ∧
      (∀ j', j < j' → ¬ hasDone (kview fs) (.stg j')) ∧ ViewsLt fs (fresh l 0) := hg.2.2.2.2
  have hsn : (kview fs).pc .store = none := by
    show fs.pcache .store = none
    cases e : fs.pcache .store with
    | none => rfl
    | some _ => exact absurd ((hl _).2 (by simp [e])) hm
  rcases h with ⟨y, i, hy, hi, rfl⟩ | ⟨he, rfl⟩ | rfl
  · have hd : hasDone (kview fs) (.stg j) := by simp [hasDone, View.ino, kview, hy, hi]
    refine good_same hg ⟨.stg hsn hd (fun j' hj' => ?_), hv⟩
    exact Nat.le_of_not_lt (fun hlt => hk j' hlt hj')
  · refine good_findFrom hg hl hm (fun j' hj' hd => ?_) hv
    rcases Nat.lt_or_eq_of_le hj' with hlt | rfl
    · exact hk j' hlt hd
    · exact hd (by rw [kino_ents]; exact he)
  · exact good_same hg trivial

theorem good_readSO {src : DName} {l : List DName} {g : Nat} (hg : Good P Q G F fs (.readSO src l g))
    (hn : walNext (.readSO src l g) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨e, h⟩ := step_read hs
  rw [e]
  obtain ⟨hc, hv⟩ : Cand (kview fs) (some src) ∧ ViewsLt fs (fresh l g) := hg.2.2.2.2
  rcases h with ⟨y, i, hy, hi, rfl⟩ | ⟨he, rfl⟩ | rfl
  · exact good_same hg ⟨hc, hv, by simp [cont, View.ino, kview, hy, hi]⟩
  · exact good_same hg ⟨hc, hv, by simp [cont, kino_ents, he]⟩
  · exact good_same hg trivial

theorem good_readSL {src : DName} {l : List DName} {g : Nat} {co : Bytes} (hg : Good P Q G F fs (.readSL src l g co))
    (hn : walNext (.readSL src l g co) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨e, h⟩ := step_read hs
  rw [e]
  obtain ⟨hc, hv, rfl⟩ : Cand (kview fs) (some src) ∧ ViewsLt fs (fresh l g) ∧ co = cont (kview fs) src objF :=
    hg.2.2.2.2
  have hok := hg.1 _ (isView_k fs) _ _ (rep_cand hc)
  rcases h with ⟨y, i, hy, hi, rfl⟩ | ⟨he, rfl⟩ | rfl
  · have : cont (kview fs) src logF = (fs.files i).cache := by simp [cont, View.ino, kview, hy, hi]
    rw [this] at hok; exact good_same hg ⟨hok, hv⟩
  · have : cont (kview fs) src logF = [] := by simp [cont, kino_ents, he]
    rw [this] at hok; exact good_same hg ⟨hok, hv⟩
  · exact good_same hg trivial

end Mochi.Swap.Proof
