import Mochi.Impl.Fast.Proof.CkptLoad

/-!
# A checkpointed command

`shell_step`: on `FGood` files whose head file is unreadable or a checkpoint
for them (`CkInv`), what the shell runs emits the actions of `Fast.run`,
grows the files by whole frames and records into `FGood` files, and every
checkpoint it writes is a checkpoint for them.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

/-- The plain actions (as `cacts`). -/
def actsOf (acts : List CAct) : List Action := acts.filterMap fun a => match a with
  | .act x => some x
  | _ => none

/-- The checkpoints written (as `headsOf`). -/
def headsIn (acts : List CAct) : List Bytes := acts.filterMap fun a => match a with
  | .writeHead b => some b
  | _ => none

/-- What the shell runs (as `shellRun`). -/
def shellR (c : Cmd) (files : List (List String × Bytes)) (ck L O : Bytes) : List CAct :=
  match runC c ck L none files with
  | [.needObjects] => runC c ck L (some O) files
  | acts => acts

/-- `runC` after the load. -/
def bodyC (cmd : Cmd) (files : List (List String × Bytes)) (st : FState) (objLen pending : Nat) (log : Bytes) :
    List CAct :=
  match cmd with
  | .snapshot _ on ag it rd =>
    if !wfB (mkWorkspace files) then [.act (.err "the directory is not a valid workspace\n")] else
    match st.doSnapshot (mkWorkspace files) on ag it rd with
    | .ok (st', acts) => acts.map .act ++
        ckptActs (pending + (if on.isNone then 2 else 1)) st'
          (objLen + (appended objFile acts).length) (log.length + (appended logFile acts).length)
          (lastFrameOf (appended logFile acts))
    | .error e => [.act (.err (e ++ "\n"))]
  | .mergeHeads ag it => match st.doMergeHeads ag it with
    | .ok (st', acts) => acts.map .act ++
        ckptActs (pending + 2) st'
          (objLen + (appended objFile acts).length) (log.length + (appended logFile acts).length)
          (lastFrameOf (appended logFile acts))
    | .error e => [.act (.err (e ++ "\n"))]
  -- C27-R-modes-land: a mode change appends the same two records as a merge-heads
  | .chmods ag it ops => match st.doChmods ops ag it with
    | .ok (st', acts) => acts.map .act ++
        ckptActs (pending + 2) st'
          (objLen + (appended objFile acts).length) (log.length + (appended logFile acts).length)
          (lastFrameOf (appended logFile acts))
    | .error e => [.act (.err (e ++ "\n"))]
  | .log => st.showLog.map .act
  | .show none p => (FState.showView st.headView p).map .act
  | .show (some i) p =>
    if st.mainSet.contains i then (FState.showView (st.changeView i) p).map .act
    else [.act (.err s!"change {i} has not landed\n")]
  | .merge c => match st.land c with
    | some st' =>
      let r := writeRecords Codec.bytes [.land c]
      [.act (.append logFile r), .act (say s!"change {c} landed\n")] ++
        ckptActs (pending + 1) st' objLen (log.length + r.length) (lastFrameOf r)
    | none => [.act (.err s!"cannot land change {c}\n")]
  | _ => []

theorem runC_eq {c : Cmd} (hc : c ≠ .recover) (hi : c ≠ .init) (ck L : Bytes) (ob : Option Bytes) files :
    runC c ck L ob files = match (if needsFull c then loadFull ob L else loadC ck L ob) with
      | .needObjects => [.needObjects]
      | .err e => [.act (.err (e ++ "\n"))]
      | .ok st objLen pending => bodyC c files st objLen pending L := by
  cases c <;> first | exact absurd rfl hc | exact absurd rfl hi | rfl

/-! ## Action lists -/

theorem actsOf_append (a b : List CAct) : actsOf (a ++ b) = actsOf a ++ actsOf b := by
  simp [actsOf, List.filterMap_append]

theorem headsIn_append (a b : List CAct) : headsIn (a ++ b) = headsIn a ++ headsIn b := by
  simp [headsIn, List.filterMap_append]

theorem actsOf_map (l : List Action) : actsOf (l.map .act) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, actsOf, List.filterMap_cons] at ih ⊢; rw [ih]

theorem headsIn_map (l : List Action) : headsIn (l.map .act) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, headsIn, List.filterMap_cons] at ih ⊢; exact ih

theorem actsOf_ckpt (p : Nat) (st : FState) (n m : Nat) (l : Bytes) : actsOf (ckptActs p st n m l) = [] := by
  unfold ckptActs; split <;> rfl

theorem headsIn_ckpt (p : Nat) (st : FState) (n m : Nat) (l : Bytes) :
    ∀ h ∈ headsIn (ckptActs p st n m l), h = frame (ckptC.enc (st.toCkpt n m l)) := by
  unfold ckptActs; split
  · intro h hh; cases hh
  · intro h hh; simpa [headsIn] using hh

theorem map_act_ne {l : List Action} {x : CAct} (h : x ∈ l.map CAct.act) : x ≠ .needObjects := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 h; simp

theorem ckpt_mem_ne {p : Nat} {st : FState} {n m : Nat} {l : Bytes} {x : CAct} (h : x ∈ ckptActs p st n m l) :
    x ≠ .needObjects := by
  unfold ckptActs at h; split at h
  · cases h
  · simp at h; subst h; simp

theorem bodyC_ne (c : Cmd) files st n p L : bodyC c files st n p L ≠ [.needObjects] := by
  intro he
  have hx : CAct.needObjects ∈ bodyC c files st n p L := by rw [he]; simp
  have hne : ∀ x ∈ bodyC c files st n p L, x ≠ .needObjects := by
    intro x hx
    unfold bodyC at hx
    split at hx
    · split at hx
      · simp at hx; subst hx; simp
      · split at hx
        · rcases List.mem_append.1 hx with h | h
          · exact map_act_ne h
          · exact ckpt_mem_ne h
        · simp at hx; subst hx; simp
    · split at hx
      · rcases List.mem_append.1 hx with h | h
        · exact map_act_ne h
        · exact ckpt_mem_ne h
      · simp at hx; subst hx; simp
    -- C27-R-modes-land: the mode change, the same shape as the merge-heads above
    · split at hx
      · rcases List.mem_append.1 hx with h | h
        · exact map_act_ne h
        · exact ckpt_mem_ne h
      · simp at hx; subst hx; simp
    · exact map_act_ne hx
    · exact map_act_ne hx
    · split at hx
      · exact map_act_ne hx
      · simp at hx; subst hx; simp
    · split at hx
      · rcases List.mem_append.1 hx with h | h
        · simp at h; rcases h with rfl | rfl <;> simp
        · exact ckpt_mem_ne h
      · simp at hx; subst hx; simp
    · cases hx
  exact hne _ hx rfl

/-! ## The load -/

theorem load_cases {O L : Bytes} {B : FState} (G : FGood O L B) {ck : Bytes} (H : CkInv O L ck) (c : Cmd)
    (ob : Option Bytes) (hob : ob = none ∨ ob = some O) :
    ((if needsFull c then loadFull ob L else loadC ck L ob) = .needObjects ∧ ob = none) ∨
      ∃ A p, (if needsFull c then loadFull ob L else loadC ck L ob) = .ok A O.length p ∧ FState.CkRel A B ∧
        (needsFull c = true → A = B) := by
  have full : (loadFull ob L = .needObjects ∧ ob = none) ∨
      ∃ p, loadFull ob L = .ok B O.length p := by
    rcases hob with rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨B.main.size, by simp only [loadFull, G.load]⟩
  by_cases hf : needsFull c = true
  · simp only [hf, ↓reduceIte]
    rcases full with h | ⟨p, h⟩
    · exact .inl h
    · exact .inr ⟨B, p, h, FState.CkRel.refl B, fun _ => rfl⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    rcases H with h | ⟨k, hk, hok⟩
    · have : loadC ck L ob = loadFull ob L := by rw [loadC_eq]; unfold loadC0; rw [h]
      rw [this]
      rcases full with h | ⟨p, h⟩
      · exact .inl h
      · exact .inr ⟨B, p, h, FState.CkRel.refl B, fun _ => rfl⟩
    · rcases loadC_rel G hk hok ob hob with h | ⟨A, p, h, R⟩
      · exact .inl h
      · exact .inr ⟨A, p, h, R, fun h' => by first | exact absurd h' hf | exact h'.elim⟩

/-- The shell's run is the body on a related state. -/
theorem shellR_eq {O L : Bytes} {B : FState} (G : FGood O L B) {ck : Bytes} (H : CkInv O L ck) {c : Cmd}
    (hc : c ≠ .recover) (hi : c ≠ .init) files :
    ∃ A p, shellR c files ck L O = bodyC c files A O.length p L ∧ FState.CkRel A B ∧
      (needsFull c = true → A = B) := by
  unfold shellR
  rcases load_cases G H c none (.inl rfl) with ⟨h, -⟩ | ⟨A, p, h, R, hA⟩
  · rw [runC_eq hc hi, h]
    simp only
    rcases load_cases G H c (some O) (.inr rfl) with ⟨-, h'⟩ | ⟨A, p, h', R, hA⟩
    · cases h'
    · rw [runC_eq hc hi, h']
      exact ⟨A, p, rfl, R, hA⟩
  · rw [runC_eq hc hi, h]
    simp only
    split
    · next heq => exact absurd heq (bodyC_ne _ _ _ _ _ _)
    · exact ⟨A, p, rfl, R, hA⟩

end Mochi.Impl.Fast
