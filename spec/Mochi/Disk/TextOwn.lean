import Mochi.Disk.Reads
import Mochi.Impl.Fast.Proof.StoreInv
import Mochi.Forge.LogF

/-!
# C16-R-disk: a line's text without the store's text table

The loaded state keeps every line text of the store in one map (`st.texts`,
2.3 million on Cove). A page built from the mapped tables (C27-T: under 1 GB)
decodes a change only when it needs it, so it must find a text by decoding the
change that holds it.

* `texts_load`: after `FState.load`, `st.texts[x]?` is the text the **last**
  submitted object holding `x` gives it (`List.lookup` within the object).
* `objsOf_load`: the store's objects in store order are the submitted objects
  (with `st.Inv`, whose store order has no repeats).
* With the text ids strictly increasing in store order (`TextMono`; Mochi's,
  kitty's and Cove's stores all are: 236,084, 49,536 and 2,292,855 texts),
  at most one object holds `x`, and it is the last object whose first text id
  is at most `x` (`ownerOf`, over the small table `ownRows`: one row per change
  with texts, 16,893 on Cove): **`texts_own`**.
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Codec

/-! ## The texts after replay -/

theorem foldr_ins_get (ts : List (Nat × ByteArray)) (m : Std.HashMap Nat ByteArray) (x : Nat) :
    (ts.foldr (fun (p : Nat × ByteArray) m => m.insert p.1 p.2) m)[x]? = (ts.lookup x).or m[x]? := by
  induction ts with
  | nil => simp
  | cons p ts ih =>
    obtain ⟨i, b⟩ := p
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, List.lookup_cons]
    by_cases h : i = x
    · subst h; simp
    · have h1 : (i == x) = false := by simp [h]
      have h2 : (x == i) = false := by simp [Ne.symm h]
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ih]

theorem submit_texts {o : CObj} {st s : FState} (h : st.submit o = some s) :
    s.texts = o.texts.foldr (fun (p : Nat × ByteArray) m => m.insert p.1 p.2) st.texts := by
  unfold FState.submit at h
  split at h
  · cases h
  · cases h; rfl

theorem land_texts {i : ChangeId} {st s : FState} (h : st.land i = some s) : s.texts = st.texts := by
  unfold FState.land at h
  cases ho : st.changes[i]? with
  | none => simp [ho] at h
  | some o =>
    simp only [ho, Option.bind_some, bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

/-- The text the last object of `L` holding `x` gives it. -/
def lastText (L : List CObj) (x : Nat) : Option ByteArray :=
  L.reverse.findSome? fun o => o.texts.lookup x

theorem lastText_append (L : List CObj) (o : CObj) (x : Nat) :
    lastText (L ++ [o]) x = (o.texts.lookup x).or (lastText L x) := by
  unfold lastText
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.findSome?_cons]
  cases o.texts.lookup x <;> rfl

/-- **Replay's texts**: what the submitted objects give, last first, then the texts before. -/
theorem texts_replay : ∀ (rs : List (Record Cli.Hash)) (st st' : FState),
    rs.foldlM FState.replay st = .ok st' →
      ∀ x, st'.texts[x]? = (lastText (rs.filterMap (subObj st.objs)) x).or st.texts[x]?
  | [], st, st', h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; intro x; simp [lastText]
  | r :: rs, st, st', h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hr : FState.replay st r with
    | error e => rw [hr] at h; cases h
    | ok t =>
    rw [hr] at h
    have ih := texts_replay rs t st' h
    cases r with
    | land c =>
      unfold FState.replay at hr
      simp only [bind, Except.bind] at hr
      cases hl : st.land c with
      | none => rw [hl] at hr; cases hr
      | some s =>
      rw [hl] at hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      subst hr
      intro x
      rw [ih x]
      simp only [land_texts hl, (Mochi.Disk.land_changes hl).2, List.filterMap_cons, subObj]
    | submit hh =>
      unfold FState.replay at hr
      simp only [bind, Except.bind] at hr
      cases ho : st.objs.getObj cobjC hh with
      | none => rw [ho] at hr; cases hr
      | some o =>
      rw [ho] at hr
      cases hs : st.submit o with
      | none => simp [hs] at hr
      | some s =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at hr
      subst hr
      intro x
      rw [ih x]
      have hobj : s.objs = st.objs := (submit_changes hs).2.2
      simp only [hobj, List.filterMap_cons, subObj, ho, submit_texts hs, foldr_ins_get]
      unfold lastText
      rw [List.reverse_cons, List.findSome?_append, List.findSome?_singleton]
      cases (List.filterMap (subObj st.objs) rs).reverse.findSome? (fun o => o.texts.lookup x) <;>
        cases o.texts.lookup x <;> rfl

/-- **After `FState.load`, a text is the last submitted object's.** -/
theorem texts_load {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (x : Nat) :
    st.texts[x]? = lastText (subsSpec (readFrames o).1 ((readRecords Codec.bytes l).1.getD [])) x := by
  unfold FState.load at h
  rcases hf : readFrames o with ⟨fs, otail⟩
  rcases hrr : readRecords Codec.bytes l with ⟨rs?, ok⟩
  simp only [hf, hrr] at h
  cases ht : otail.isEmpty <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  cases ho : fs.foldlM (fun s b => (FObjs.put b s).map (·.2)) {} with
  | none => simp [ho] at h
  | some os =>
  simp only [ho] at h
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  cases hrs : rs? with
  | none => simp [hrs] at h
  | some rs =>
  simp only [hrs] at h
  rw [texts_replay rs _ st h x]
  have e0 : (({ (default : FState) with objs := os } : FState).texts[x]?) = none :=
    Std.HashMap.getElem?_empty
  rw [e0, Option.or_none]
  simp only [Option.getD_some]
  unfold subsSpec
  congr 2
  funext r
  cases r with
  | submit hh => exact getObj_table ho hh
  | land _ => rfl

/-! ## The store's objects -/

theorem filterMap_find_ids : ∀ (P L : List CObj), ((P ++ L).map (·.id)).Nodup →
    (L.map (·.id)).filterMap (fun i => (P ++ L).find? (·.id == i)) = L
  | _, [], _ => rfl
  | P, a :: L, hn => by
    have hfa : (P ++ a :: L).find? (·.id == a.id) = some a := by
      rw [List.find?_append]
      have hP : P.find? (·.id == a.id) = none := by
        rw [List.find?_eq_none]
        intro q hq hqa
        have hq' : q.id = a.id := by simpa using hqa
        rw [List.map_append, List.nodup_append] at hn
        exact hn.2.2 q.id (List.mem_map.2 ⟨q, hq, rfl⟩) a.id (by simp) hq'
      rw [hP]; simp
    have ih := filterMap_find_ids (P ++ [a]) L (by simpa using hn)
    rw [List.append_assoc, List.singleton_append] at ih
    simp only [List.map_cons, List.filterMap_cons, hfa, ih]

/-- **The store's objects in store order are the submitted objects.** -/
theorem objsOf_load {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (hn : st.storeOrder.toList.Nodup) :
    Mochi.Forge.LogF.objsOf st = subsSpec (readFrames o).1 ((readRecords Codec.bytes l).1.getD []) := by
  have ho := (order_load h).1
  unfold Mochi.Forge.LogF.objsOf
  rw [ho] at hn ⊢
  have hc : ∀ i, st.changes[i]? = (subsSpec (readFrames o).1 ((readRecords Codec.bytes l).1.getD [])).find? (·.id == i) :=
    fun i => (changes_load h i).trans rfl
  simp only [hc]
  have := filterMap_find_ids [] (subsSpec (readFrames o).1 ((readRecords Codec.bytes l).1.getD [])) (by simpa using hn)
  simpa using this

/-! ## One owner per text id -/

/-- The text ids of `L`, in order. -/
def textIds (L : List CObj) : List Nat := L.flatMap fun o => o.texts.map (·.1)

/-- The text ids strictly increase (checked when the tables are written). -/
def TextMono (L : List CObj) : Prop := (textIds L).Pairwise (· < ·)

/-- One row per object with texts: its first text id and its id. -/
def ownRows (L : List CObj) : List (Nat × ChangeId) :=
  L.filterMap fun o => o.texts.head?.map fun t => (t.1, o.id)

/-- The last row whose first text id is at most `x`. -/
def ownerOf (R : List (Nat × ChangeId)) (x : Nat) : Option ChangeId :=
  ((R.filter fun r => decide (r.1 ≤ x)).getLast?).map (·.2)

/-- `x`'s text from its owner, found with `get`. -/
def textOwn (get : ChangeId → Option CObj) (R : List (Nat × ChangeId)) (x : Nat) : Option ByteArray :=
  (ownerOf R x).bind fun c => (get c).bind fun o => o.texts.lookup x

theorem lookup_none_of {ts : List (Nat × ByteArray)} {x : Nat} (h : ∀ p ∈ ts, p.1 ≠ x) : ts.lookup x = none := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨i, b⟩ := p
    rw [List.lookup_cons]
    have hi : (x == i) = false := by simpa using (h (i, b) (by simp)).symm
    simp only [hi]
    exact ih fun q hq => h q (by simp [hq])

theorem lastText_none {L : List CObj} {x : Nat} (h : ∀ i ∈ textIds L, i ≠ x) : lastText L x = none := by
  unfold lastText
  rw [List.findSome?_eq_none_iff]
  intro o ho
  apply lookup_none_of
  intro p hp hpx
  exact h p.1 (List.mem_flatMap.2 ⟨o, List.mem_reverse.1 ho, List.mem_map.2 ⟨p, hp, rfl⟩⟩) hpx

theorem ownerOf_append (R : List (Nat × ChangeId)) (r : Nat × ChangeId) (x : Nat) :
    ownerOf (R ++ [r]) x = if r.1 ≤ x then some r.2 else ownerOf R x := by
  unfold ownerOf
  rw [List.filter_append]
  by_cases h : r.1 ≤ x
  · simp [h]
  · simp [h]

/-- **With strictly increasing text ids, the last holder of `x` is its owner.** -/
theorem lastText_own (get : ChangeId → Option CObj) :
    ∀ (L : List CObj), TextMono L → (∀ o ∈ L, get o.id = some o) →
      ∀ x, lastText L x = textOwn get (ownRows L) x := by
  intro L0
  rw [← List.reverse_reverse L0]
  generalize L0.reverse = R
  induction R with
  | nil => intro _ _ x; rfl
  | cons o R ih0 =>
    rw [List.reverse_cons]
    generalize R.reverse = L at ih0 ⊢
    have ih := ih0
    intro hm hg x
    have hm' : TextMono L ∧ (o.texts.map (·.1)).Pairwise (· < ·) ∧
        ∀ a ∈ textIds L, ∀ b ∈ o.texts.map (·.1), a < b := by
      unfold TextMono textIds at hm
      rw [List.flatMap_append, List.flatMap_singleton, List.pairwise_append] at hm
      exact hm
    have hL := ih hm'.1 (fun q hq => hg q (by simp [hq])) x
    rw [lastText_append]
    unfold textOwn
    unfold ownRows
    rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    cases ht : o.texts with
    | nil =>
      simp only [List.lookup, Option.none_or, List.head?_nil, Option.map_none, Option.toList_none,
        List.append_nil]
      exact hL
    | cons t ts =>
      simp only [List.head?_cons, Option.map_some, Option.toList_some]
      rw [ownerOf_append]
      by_cases hx : t.1 ≤ x
      · simp only [hx, ↓reduceIte, Option.bind_some, hg o (by simp)]
        rw [← ht]
        cases hlo : o.texts.lookup x with
        | some b => rfl
        | none =>
          rw [Option.none_or]
          apply lastText_none
          intro i hi hix
          have := hm'.2.2 i hi t.1 (by rw [ht]; simp)
          omega
      · simp only [hx, ↓reduceIte]
        have hn : (t :: ts).lookup x = none := by
          apply lookup_none_of
          intro p hp hpx
          rcases List.mem_cons.1 hp with e | e
          · subst e; omega
          · have hp2 := hm'.2.1
            rw [ht, List.map_cons, List.pairwise_cons] at hp2
            have := hp2.1 p.1 (List.mem_map.2 ⟨p, e, rfl⟩)
            omega
        rw [hn, Option.none_or]
        exact hL

/-- **A text through its owner is the loaded state's**, when the store's text ids increase. -/
theorem texts_own {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (I : st.Inv)
    (hm : TextMono (Mochi.Forge.LogF.objsOf st)) (x : Nat) :
    st.texts[x]? = textOwn (fun c => st.changes[c]?) (ownRows (Mochi.Forge.LogF.objsOf st)) x := by
  rw [texts_load h x, ← objsOf_load h I.ordNodup]
  apply lastText_own _ _ hm _ x
  intro q hq
  unfold Mochi.Forge.LogF.objsOf at hq
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 hq
  rw [I.chgId c q hc]; exact hc

end Mochi.Disk
