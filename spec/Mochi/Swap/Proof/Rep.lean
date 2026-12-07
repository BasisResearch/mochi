import Mochi.Swap.Proof.View
import Mochi.Crash.Proof.Frames

/-!
# What a boot reports from a view

`Cand V d`: the boot's source in view `V` (`Wal.lean`): `.mochi` if present;
else the highest `s<k>` holding `complete`; else the highest `o<k>`; else
nothing. `Rep V o r`: the boot reports objects `o` and records `r` — the frames
of the source's two files, or nothing. (The fast path reports `.mochi`'s files,
and the slow path copies the source's valid frames, which read the same.)

`ObsEq V V'`: the two views agree on everything `Cand` and `Rep` look at, so
they report the same (`rep_obsEq`).
-/

namespace Mochi.Swap.Proof

open Mochi.Crash (Bytes Ino Name Dir DOp objF logF dirtyF valid)
open Mochi.Impl (readLog)

/-- The inode of file `f` in store directory `d`. -/
def View.ino (V : View) (d : DName) (f : Name) : Option Ino := (V.pc d).bind fun x => V.dc x f

/-- The bytes of file `f` in store directory `d` (empty if there is none). -/
def cont (V : View) (d : DName) (f : Name) : Bytes :=
  match V.ino d f with
  | some i => V.fc i
  | none => []

def hasDone (V : View) (d : DName) : Prop := V.ino d doneF ≠ none

inductive Cand (V : View) : Option DName → Prop
  | store : V.pc .store ≠ none → Cand V (some .store)
  | stg {k} : V.pc .store = none → hasDone V (.stg k) → (∀ j, hasDone V (.stg j) → j ≤ k) →
      Cand V (some (.stg k))
  | old {k} : V.pc .store = none → (∀ j, ¬ hasDone V (.stg j)) → V.pc (.old k) ≠ none →
      (∀ j, V.pc (.old j) ≠ none → j ≤ k) → Cand V (some (.old k))
  | none : V.pc .store = none → (∀ j, ¬ hasDone V (.stg j)) → (∀ j, V.pc (.old j) = none) → Cand V none

def srcC (V : View) : Option DName → Name → Bytes
  | some d, f => cont V d f
  | none, _ => []

def Rep (V : View) (o r : List Bytes) : Prop :=
  ∃ d, Cand V d ∧ o = readLog (srcC V d objF) ∧ r = readLog (srcC V d logF)

/-- A name the boot may take its source from. -/
def Relevant (V : View) (d : DName) : Prop := d = .store ∨ hasDone V d ∨ ∃ k, d = .old k

structure ObsEq (V V' : View) : Prop where
  store : V.pc .store = none ↔ V'.pc .store = none
  old : ∀ k, V.pc (.old k) = none ↔ V'.pc (.old k) = none
  done : ∀ k, hasDone V (.stg k) ↔ hasDone V' (.stg k)
  cont : ∀ d, Relevant V' d → cont V d objF = cont V' d objF ∧ cont V d logF = cont V' d logF

theorem cand_obsEq {V V' : View} (h : ObsEq V V') {d : Option DName} (hc : Cand V' d) : Cand V d := by
  cases hc with
  | store hs => exact .store (fun e => hs (h.store.1 e))
  | stg hs hd hmax => exact .stg (h.store.2 hs) ((h.done _).2 hd) (fun j hj => hmax j ((h.done j).1 hj))
  | old hs hn ho hmax =>
    exact .old (h.store.2 hs) (fun j hj => hn j ((h.done j).1 hj)) (fun e => ho ((h.old _).1 e))
      (fun j hj => hmax j (fun e => hj ((h.old j).2 e)))
  | none hs hn ho => exact .none (h.store.2 hs) (fun j hj => hn j ((h.done j).1 hj)) (fun j => (h.old j).2 (ho j))

theorem cand_relevant {V : View} {d : DName} (hc : Cand V (some d)) : Relevant V d := by
  cases hc with
  | store => exact Or.inl rfl
  | stg _ hd _ => exact Or.inr (Or.inl hd)
  | old => exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem rep_obsEq {V V' : View} (h : ObsEq V V') {o r : List Bytes} (hr : Rep V' o r) : Rep V o r := by
  obtain ⟨d, hc, rfl, rfl⟩ := hr
  refine ⟨d, cand_obsEq h hc, ?_, ?_⟩
  · cases d with
    | none => rfl
    | some d => simp only [srcC]; rw [(h.cont d (cand_relevant hc)).1]
  · cases d with
    | none => rfl
    | some d => simp only [srcC]; rw [(h.cont d (cand_relevant hc)).2]

theorem obsEq_refl (V : View) : ObsEq V V :=
  ⟨Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-! ## The report from a known source -/

theorem rep_store {V : View} (hs : V.pc .store ≠ none) {o r : List Bytes} (hr : Rep V o r) :
    o = readLog (cont V .store objF) ∧ r = readLog (cont V .store logF) := by
  obtain ⟨d, hc, rfl, rfl⟩ := hr
  cases hc with
  | store => exact ⟨rfl, rfl⟩
  | stg h => exact absurd h hs
  | old h => exact absurd h hs
  | none h => exact absurd h hs

theorem rep_stg {V : View} {n : Nat} (hs : V.pc .store = none) (hd : hasDone V (.stg n))
    (hmax : ∀ j, hasDone V (.stg j) → j ≤ n) {o r : List Bytes} (hr : Rep V o r) :
    o = readLog (cont V (.stg n) objF) ∧ r = readLog (cont V (.stg n) logF) := by
  obtain ⟨d, hc, rfl, rfl⟩ := hr
  cases hc with
  | store h => exact absurd hs h
  | @stg k _ hk hmk =>
    have : k = n := Nat.le_antisymm (hmax k hk) (hmk n hd)
    subst this; exact ⟨rfl, rfl⟩
  | old _ hn => exact absurd hd (hn n)
  | none _ hn => exact absurd hd (hn n)

/-! ## Views that differ in one place -/

/-- Views that differ only in directory `x`, which only the staging name `s<n>`
names, and which holds no `complete` in either. -/
theorem obsEq_dir {V V' : View} {x : DId} {n : Nat} (hp : V'.pc = V.pc) (hf : V'.fc = V.fc)
    (hd : ∀ y, y ≠ x → V'.dc y = V.dc y) (honly : ∀ d, V.pc d = some x → d = .stg n)
    (hn : V.dc x doneF = none) (hn' : V'.dc x doneF = none) : ObsEq V V' := by
  have hino : ∀ d f, d ≠ .stg n → V'.ino d f = V.ino d f := by
    intro d f hne
    simp only [View.ino, hp]
    cases h : V.pc d with
    | none => rfl
    | some y =>
      simp only [Option.bind_some]
      rw [hd y (fun e => hne (honly d (e ▸ h)))]
  have hdone : ∀ k, hasDone V (.stg k) ↔ hasDone V' (.stg k) := by
    intro k
    by_cases hk : (DName.stg k) = .stg n
    · simp only [hasDone, View.ino, hp, hk]
      cases h : V.pc (.stg n) with
      | none => simp
      | some y =>
        simp only [Option.bind_some]
        by_cases hy : y = x
        · subst hy; rw [hn, hn']
        · rw [hd y hy]
    · simp only [hasDone]; rw [hino _ _ hk]
  refine ⟨by rw [hp], fun k => by rw [hp], hdone, fun d hrel => ?_⟩
  cases h : V.pc d with
  | none => simp [cont, View.ino, hp, h]
  | some y =>
    by_cases hy : y = x
    · subst hy
      have hdn := honly d h
      subst hdn
      rcases hrel with h' | h' | ⟨k, h'⟩
      · cases h'
      · exact absurd h' (by simp [hasDone, View.ino, hp, h, hn'])
      · cases h'
    · simp [cont, View.ino, hp, h, hd y hy, hf]

end Mochi.Swap.Proof
