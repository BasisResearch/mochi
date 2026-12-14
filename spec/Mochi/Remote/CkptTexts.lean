import Mochi.Impl.Fast.Cli

/-!
# The store's texts are the texts of the changes it holds (C27-R-clone-ckpt, B1)

Kiran approved shipping only main's texts in a checkpoint (option B1), which means a client
reconstructs `Repo.Src.text` from the checkpoint **and the objects it fetched**. For
`srcOfCkpt_eq` to stay the equality it is, that reconstruction has to be `st.texts` on the
nose, so the store owes one fact nothing in the tree yet states:

> every text the store holds is one that a change it holds carries, resolved in submission
> order.

`submit` makes it true by construction -- `texts := o.texts.foldr (fun (i, b) m => m.insert i b)
st.texts` -- and `land` cannot disturb it, since it writes only `main`, `mainSet`, `snaps`,
`head` and `headIs`. This file proves it for the empty store, carries it through `submit`,
`land` and `replay`, and lifts it through `FState.load`'s fold.

It is a **standalone** predicate, not a field on `Impl/Fast/Proof/StoreInv.lean`'s `Inv`: that
structure has sixteen fields and none about texts, and adding one would oblige every site
that builds an `Inv` to discharge it. Nothing here touches a shared statement.
-/

namespace Mochi.Remote.CkptClone

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- The text the store resolves for `x`: the last change submitted that carries it wins, and
within one change the first entry wins -- which is how `submit` folds them in (`foldr`, so the
head of `o.texts` is inserted last). -/
def textsOf (st : FState) (x : Nat) : Option ByteArray :=
  st.storeOrder.toList.reverse.findSome? fun i => (st.changes[i]?).bind fun o => o.texts.lookup x

/-- **The store's texts are the texts of its changes.** -/
def TextsOK (st : FState) : Prop := ∀ x, st.texts[x]? = textsOf st x

/-- Folding a list of texts in right-to-left, as `submit` does: the first entry wins, and
anything the list does not name is left as it was. -/
theorem foldr_insert_lookup (x : Nat) :
    ∀ (l : List (Nat × ByteArray)) (m : Std.HashMap Nat ByteArray),
      (l.foldr (fun (i, b) m => m.insert i b) m)[x]? = (l.lookup x).or m[x]?
  | [], m => by simp [List.lookup]
  | p :: l, m => by
    rw [List.foldr_cons, Std.HashMap.getElem?_insert]
    by_cases h : x = p.1
    · subst h; simp [List.lookup]
    · have hb : (x == p.1) = false := beq_eq_false_iff_ne.mpr h
      simp only [List.lookup, hb, beq_iff_eq]
      rw [if_neg (by simpa using fun hx => h hx.symm), foldr_insert_lookup x l m]

theorem findSome?_congr {α β : Type} {f g : α → Option β} :
    ∀ (l : List α) (_ : ∀ x ∈ l, f x = g x), l.findSome? f = l.findSome? g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h x (List.mem_cons_self ..),
      findSome?_congr l fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The three fields of `submit` this rests on, and the guard it ran under. -/
theorem submit_fields {st st' : FState} {o : CObj} (h : st.submit o = some st') :
    st'.texts = o.texts.foldr (fun (i, b) m => m.insert i b) st.texts ∧
      st'.changes = st.changes.insert o.id o ∧
      st'.storeOrder = st.storeOrder.push o.id ∧ st.changes.contains o.id = false := by
  unfold FState.submit at h
  by_cases hc : st.changes.contains o.id = true
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, rfl, by simpa using hc⟩

/-- **`submit` preserves it**: the change it adds carries the texts it adds, and everything
already there is resolved as before. The guard that the id is new is all this needs -- an id
already in `storeOrder` but not in `changes` would answer `none` on both sides. -/
theorem textsOK_submit {st st' : FState} {o : CObj} (h : st.submit o = some st')
    (hok : TextsOK st) : TextsOK st' := by
  obtain ⟨ht, hc, ho, hfresh⟩ := submit_fields h
  intro x
  rw [ht, foldr_insert_lookup x, hok x]
  unfold textsOf
  rw [ho]
  simp only [Array.toList_push, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.findSome?_cons]
  rw [hc]
  simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte, Option.bind_some]
  cases hl : o.texts.lookup x with
  | some b => simp
  | none =>
    simp only [Option.none_or]
    refine findSome?_congr _ fun i _ => ?_
    by_cases hi : (o.id == i) = true
    · have hio : i = o.id := (beq_iff_eq.mp hi).symm
      subst hio
      rw [if_pos hi, Std.HashMap.getElem?_eq_none (by simpa using hfresh)]
      simp [hl]
    · rw [if_neg hi]

/-- **`land` cannot disturb it**: it writes `main`, `mainSet`, `snaps`, `head` and `headIs`,
and none of `texts`, `changes` or `storeOrder`. -/
theorem land_fields {st st' : FState} {i : ChangeId} (h : FState.land i st = some st') :
    st'.texts = st.texts ∧ st'.changes = st.changes ∧ st'.storeOrder = st.storeOrder := by
  cases ho : st.changes[i]? with
  | none => simp [FState.land, ho] at h
  | some o =>
    simp [FState.land, ho] at h
    obtain ⟨-, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩

theorem textsOK_land {st st' : FState} {i : ChangeId} (h : FState.land i st = some st')
    (hok : TextsOK st) : TextsOK st' := by
  obtain ⟨ht, hc, ho⟩ := land_fields h
  intro x
  rw [ht, hok x]
  unfold textsOf
  rw [hc, ho]

/-- **`replay` preserves it**, so every record of a log does. -/
theorem textsOK_replay {st st' : FState} {r : Record Cli.Hash}
    (h : FState.replay st r = .ok st') (hok : TextsOK st) : TextsOK st' := by
  cases r with
  | submit hh =>
    cases hg : st.objs.getObj cobjC hh with
    | none => simp [FState.replay, hg] at h
    | some o =>
      cases hs : st.submit o with
      | none => simp [FState.replay, hg, hs, pure, Except.pure] at h
      | some s =>
        simp [FState.replay, hg, hs, pure, Except.pure] at h
        obtain rfl := h
        have h2 := textsOK_submit hs hok
        intro x; exact h2 x
  | land c =>
    cases hs : FState.land c st with
    | none => simp [FState.replay, hs] at h
    | some s =>
      simp [FState.replay, hs, pure, Except.pure] at h
      obtain rfl := h
      have h2 := textsOK_land hs hok
      intro x; exact h2 x

/-- A property carried through the log fold, one record at a time. -/
theorem foldlM_keeps {P : FState → Prop}
    (hstep : ∀ (s : FState) (a : Record Cli.Hash) (s' : FState),
      FState.replay s a = .ok s' → P s → P s') (l : List (Record Cli.Hash)) :
    ∀ (s s' : FState), l.foldlM FState.replay s = .ok s' → P s → P s' := by
  induction l with
  | nil =>
    intro s s' h hp
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    cases h
    exact hp
  | cons a l ih =>
    intro s s' h hp
    simp only [List.foldlM_cons] at h
    cases hr : FState.replay s a with
    | error e => rw [hr] at h; exact absurd h (by simp [bind, Except.bind])
    | ok s2 => rw [hr] at h; exact ih s2 s' h (hstep s a s2 hr hp)

/-- The store a load starts from has it: no texts, no changes, nothing in the order. -/
theorem textsOK_default (os : FObjs) : TextsOK { (default : FState) with objs := os } := by
  intro x
  have h1 : (default : FState).texts = (∅ : Std.HashMap Nat ByteArray) := rfl
  have h2 : ((default : FState).storeOrder).toList = [] := rfl
  show (default : FState).texts[x]? = _
  rw [h1]
  unfold textsOf
  simp [h2]

/-- **Every state `mochi` loads has it.** The empty store has it, and every record of the log
keeps it, so for any state the client or the daemon ever holds, `st.texts` is exactly the
texts of the changes `st` holds -- which is what option B1's reconstruction of
`Repo.Src.text` from the checkpoint and the fetched objects needs. -/
theorem textsOK_load {ob lb : Bytes} {st : FState} (h : FState.load ob lb = .ok st) :
    TextsOK st := by
  simp only [FState.load, bind, Except.bind] at h
  split at h
  · split at h
    · split at h
      · split at h
        · exact foldlM_keeps (P := TextsOK) (fun s a s' hr hp => textsOK_replay hr hp) _ _ st h
            (textsOK_default _)
        · simp [throw, throwThe, MonadExceptOf.throw] at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

end Mochi.Remote.CkptClone
