import Mochi.Forge.LogF

/-!
# A checkpoint of main's content (C27-R-clone, C1 and C2)

A clone received the whole objects file and accepted it only after replaying every change
(Cove: 290 MB, 102 s, 29.6 GB). `HeadCk` is main's content alone: the tree's ops, each live
file's path and lines (line ids, `none` when conflicted), the texts of those lines, `main`, the
id counters, and the fingerprint of the server's store it was taken from.

* `ckOf st fp` takes it from a loaded state (C1).
* `ckSrc ck` is the thin source it gives; `answer_ckSrc` (C2): for the queries that need no
  store (files, a directory, a file's bytes, every file's bytes), the answer from the
  checkpoint is the answer from `srcH st`, hence (`LogF.answer_srcH`, `Thin.answer_srcOfT`) the
  forge's answer for the loaded state.

The wire (C4) and the clone client come next (board C27-R-clone).
-/

namespace Mochi.Remote.HeadCk

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.LogF

/-- The fingerprint of the store a checkpoint was taken from: how many changes it holds and how
many have landed (a pull sends it back, C5). -/
structure Fp where
  changes : Nat
  landed : Nat
  deriving Inhabited, DecidableEq

def Fp.of (st : FState) : Fp := ⟨st.storeOrder.size, st.main.size⟩

/-- Main's content. -/
structure HeadCk where
  fp : Fp
  main : List ChangeId
  nextId : Nat
  nextChange : ChangeId
  tree : List Tree.Op
  /-- each live file: inode, path, lines (`none`: conflicted) -/
  files : List (Nat × List String × Option Lines.Doc)
  /-- the texts of the live files' lines -/
  texts : List (Nat × ByteArray)
  deriving Inhabited

/-- The live files of a loaded state with their paths. -/
def liveOf (st : FState) : List (Nat × List String) := (Repo.files (srcH st)).getD []

/-- C1: main's content, from a loaded state. -/
def ckOf (st : FState) (fp : Fp) : HeadCk :=
  let src := srcH st
  let fs := liveOf st
  let ids := fs.flatMap fun x => (src.doc x.1).getD []
  ⟨fp, st.main.toList, st.nextId, st.nextChange, src.tree,
    fs.map (fun x => (x.1, x.2, src.doc x.1)),
    ids.filterMap fun x => st.texts[x]?.map (x, ·)⟩

/-- Insert each pair, in order. -/
def mapOf {β : Type} (l : List (Nat × β)) : Std.HashMap Nat β := l.foldl (fun m p => m.insert p.1 p.2) {}

/-- The thin source a checkpoint gives (as `srcH`, with no store). -/
def ckSrc (ck : HeadCk) : Repo.Src :=
  let D := mapOf (ck.files.map fun x => (x.1, x.2.2))
  let T := mapOf ck.texts
  ⟨[], ck.main, fun f => (D[f]?).getD none, ck.tree, fun x => T[x]?.map (·.toList)⟩

/-! ## Lookups -/

theorem foldl_ins {β : Type} (g : Nat → Option β) (k : Nat) : ∀ (l : List (Nat × β))
    (_ : ∀ p ∈ l, g p.1 = some p.2) (m : Std.HashMap Nat β),
    (l.foldl (fun m p => m.insert p.1 p.2) m)[k]? = if k ∈ l.map (·.1) then g k else m[k]?
  | [], _, m => by simp
  | p :: l, hl, m => by
    rw [List.foldl_cons, foldl_ins g k l (fun q hq => hl q (List.mem_cons_of_mem _ hq)),
      Std.HashMap.getElem?_insert]
    have hp := hl p (List.mem_cons_self ..)
    by_cases hk : k ∈ l.map (·.1)
    · simp [hk]
    · by_cases hx : p.1 = k
      · subst hx; simp [hk, hp]
      · simp [hk, hx]
        intro h; exact absurd h.symm hx

theorem mapOf_get {β : Type} (g : Nat → Option β) (l : List (Nat × β)) (hl : ∀ p ∈ l, g p.1 = some p.2)
    (k : Nat) : (mapOf l)[k]? = if k ∈ l.map (·.1) then g k else none := by
  unfold mapOf; rw [foldl_ins g k l hl]; simp

/-- Each live file's lines from the checkpoint are `srcH`'s. -/
theorem ckDoc (st : FState) (fp : Fp) {f : Nat} (hf : f ∈ (liveOf st).map (·.1)) :
    (ckSrc (ckOf st fp)).doc f = (srcH st).doc f := by
  have h := mapOf_get (fun f => some ((srcH st).doc f))
    ((ckOf st fp).files.map fun x => (x.1, x.2.2)) (by
      intro p hp
      simp only [ckOf, List.map_map, List.mem_map, Function.comp_def] at hp
      obtain ⟨x, _, rfl⟩ := hp; rfl) f
  have hm : f ∈ ((ckOf st fp).files.map fun x => (x.1, x.2.2)).map (·.1) := by
    simpa [ckOf, List.map_map, Function.comp_def] using hf
  simp only [ckSrc, h, hm, ite_true, Option.getD_some]

/-- The text of each line of a live file is `srcH`'s. -/
theorem ckText (st : FState) (fp : Fp) {f : Nat} (hf : f ∈ (liveOf st).map (·.1)) {d : Lines.Doc}
    (hd : (srcH st).doc f = some d) {x : Nat} (hx : x ∈ d) :
    (ckSrc (ckOf st fp)).text x = (srcH st).text x := by
  have h := mapOf_get (fun x => st.texts[x]?) (ckOf st fp).texts (by
      intro p hp
      simp only [ckOf, List.mem_filterMap, Option.map_eq_some_iff] at hp
      obtain ⟨y, _, b, hb, rfl⟩ := hp; exact hb) x
  have hid : x ∈ (liveOf st).flatMap fun y => ((srcH st).doc y.1).getD [] := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hf
    exact List.mem_flatMap.2 ⟨y, hy, by rw [hd]; exact hx⟩
  simp only [ckSrc, h]
  split
  · rfl
  · rename_i hn
    cases ht : st.texts[x]? with
    | none => simp [srcH, ht]
    | some b =>
      exfalso; apply hn
      simp only [ckOf, List.map_filterMap, List.mem_filterMap]
      exact ⟨x, hid, by simp [ht]⟩

theorem ckFiles (st : FState) (fp : Fp) : Repo.files (ckSrc (ckOf st fp)) = Repo.files (srcH st) := by
  simp only [Repo.files, ckSrc, ckOf]

/-! ## C2: the reads that need no store -/

theorem live_mem (st : FState) {fs : List (Nat × List String)} (h : Repo.files (srcH st) = some fs)
    {y : Nat × List String} (hy : y ∈ fs) : y.1 ∈ (liveOf st).map (·.1) := by
  unfold liveOf; rw [h]; exact List.mem_map_of_mem hy

theorem entries_ck (st : FState) (fp : Fp) (p : List String) :
    Views.entries (ckSrc (ckOf st fp)) p = Views.entries (srcH st) p := by
  unfold Views.entries
  rw [ckFiles]
  cases h : Repo.files (srcH st) with
  | none => simp only [Option.map_none]
  | some fs =>
    simp only [Option.map_some, Option.some.injEq]
    apply List.map_congr_left
    intro x _
    unfold Views.entryOf
    split
    · rfl
    · split
      · rename_i y hy
        rw [ckDoc st fp (live_mem st h (List.mem_of_find?_eq_some hy))]
      · rfl

theorem mapM_congr' {α β : Type} {f g : α → Option β} : ∀ (l : List α) (_ : ∀ x ∈ l, f x = g x),
    l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mapM_cons, h x (List.mem_cons_self ..),
      mapM_congr' l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem rawOf_ck (st : FState) (fp : Fp) {f : Nat} (hf : f ∈ (liveOf st).map (·.1)) :
    Views.rawOf (ckSrc (ckOf st fp)) f = Views.rawOf (srcH st) f := by
  unfold Views.rawOf
  rw [ckDoc st fp hf]
  cases hd : (srcH st).doc f with
  | none => simp only [bind, Option.bind]
  | some d =>
    have hm : d.mapM (ckSrc (ckOf st fp)).text = d.mapM (srcH st).text :=
      mapM_congr' d (fun x hx => ckText st fp hf hd hx)
    simp only [bind, Option.bind]
    rw [hm]

theorem resolve_live (st : FState) (fp : Fp) {q : String} {f : Nat}
    (h : resolve (ckSrc (ckOf st fp)) q = some f) : f ∈ (liveOf st).map (·.1) := by
  unfold resolve at h
  rw [ckFiles] at h
  cases hfs : Repo.files (srcH st) with
  | none => simp [hfs] at h
  | some fs =>
    simp only [hfs, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact live_mem st hfs (List.mem_of_find?_eq_some hy)

/-- **C2: a checkpoint answers the store-free reads as the loaded state does.** -/
theorem answer_ckSrc (st : FState) (fp : Fp) (q : Query) (h : storeFree q = true) :
    answer (ckSrc (ckOf st fp)) q = answer (srcH st) q := by
  cases q <;> simp [storeFree] at h
  · -- files
    simp only [answer]
    rw [ckFiles]
    cases hfs : Repo.files (srcH st) with
    | none => simp only [Option.map_none]
    | some fs =>
      simp only [Option.map_some, Wire.Answer.files.injEq, Option.some.injEq]
      apply List.map_congr_left
      intro y hy
      rw [ckDoc st fp (live_mem st hfs hy)]
  · -- tree
    simp only [answer]; rw [entries_ck]
  · -- raw
    rename_i q
    simp only [answer]
    have hr : resolve (ckSrc (ckOf st fp)) q = resolve (srcH st) q := by unfold resolve; rw [ckFiles]
    rw [hr]
    cases hq : resolve (srcH st) q with
    | none => rfl
    | some f =>
      rw [← hr] at hq
      simp only [rawOf_ck st fp (resolve_live st fp hq)]
  · -- raws
    simp only [answer, Views.raws]
    rw [ckFiles]
    cases hfs : Repo.files (srcH st) with
    | none => rfl
    | some fs =>
      simp only [Option.getD_some]
      refine congrArg Wire.Answer.raws (congrArg (List.map _) ?_)
      apply List.map_congr_left
      intro y hy
      rw [rawOf_ck st fp (live_mem st hfs hy)]

end Mochi.Remote.HeadCk
